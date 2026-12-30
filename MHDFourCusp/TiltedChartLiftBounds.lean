import MHDFourCusp.TiltedChartCompose
import MHDFourCusp.TiltedChartInverse
import MHDFourCusp.TiltedChartJetBound

/-!
# Uniform fourth-order physical estimates on the entire tilted pencil

The chain rule is applied at a representative in the closed period cell.
An exact translation then gives the same derivative at the point of the
sine lift. In particular no uniform bound on the centres is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullCover (Angles Slope)
open PressureRows (Chart Axis dy)
open FullSine (X)
open FullBoundary (Problem Development)
open History (angleFrom liftAngle speed)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart} {a b : Strip.Point 2}
  {i : Family} {w : Budget} {t₀ r ε κ : ℝ} {p : Slope} {z : Angles}

private def side (y : Strip.Point 2) : Angles := fun j => y j.succ

private theorem exact_labels (y : Strip.Point 2) :
    (Fin.cases (y 0) (side y) : Strip.Point 2) = y := by
  funext j
  cases j using Fin.cases <;> rfl

theorem Trial.unwind_eq (d : Trial u q₀ t₀ i ε
    (fun y : Icc a b => speed κ p (offset z y)) w)
    (hk : 0 < κ) (hκ : κ ≤ 1/12) (hp : ‖p‖ ≤ κ)
    (left : a 0 = -r) (right : b 0 = r)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (v : X) (angle : v.2.1 ∈ Icc 0 (fun _ => 2*Real.pi)) (label : v.2.2 ∈ Icc (-r) r) :
    liftedSpacing d.q t₀ v = ((d.q.J ∘ d.F) ∘ unwind κ p z) v := by
  let Y : Strip.Point 2 := Fin.cases v.2.2 v.2.1
  have hy : Y ∈ Icc a b := by
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => simpa [Y,left] using label.1
      | succ j => simpa [Y,lo] using angle.1 j
    · intro j
      cases j using Fin.cases with
      | zero => simpa [Y,right] using label.2
      | succ j => simpa [Y,up] using angle.2 j
  let y : Icc a b := ⟨Y,hy⟩
  have diff : offset z y = v.2.1-z := by
    funext j
    simp [offset,y,Y]
  have g : 0 < speed κ p (v.2.1-z) := (by norm_num : (0:ℝ) < 1/2).trans_le
    (FullCover.torus_rate hk hκ hp _).1
  change d.q.J (atLabel (t₀+v.1) y) = d.q.J (d.F (atLabel (v.1 / speed κ p (v.2.1-z)) y))
  rw [d.clock,diff,div_mul_cancel₀ _ g.ne']

/-- All derivatives, including order zero, at any representative of
the positive-cosine branch. Time is elapsed *physical* time. -/
theorem Budget.lift_bounds_order (w : Budget) (i : Family) (N : ℕ) (hN : N ≤ 12) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q₀ : Chart} {a b : Strip.Point 2} {p : Slope} {z : Angles} {t₀ r κ : ℝ}
      (d : Trial u q₀ t₀ i ε (fun y : Icc a b => speed κ p (offset z y)) w),
      (∀ j : Axis, Function.Periodic d.q.Φ ((2*Real.pi) • dy j)) →
      0 < κ → κ ≤ 1/12 → ‖p‖ ≤ κ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      ∀ y : Icc a b, (∀ j, 0 < Real.cos (angleFrom z y j)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 4 → t < d.T * speed κ p (angleFrom z y) →
      let v := (t,liftAngle z (FullLeaves.Well.coords (angleFrom z y)),y.val 0)
      ContDiffAt ℝ ∞ (liftedSpacing d.q t₀) v ∧
      ∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n (liftedSpacing d.q t₀) v‖ ≤ C := by
  obtain ⟨L,_,inv⟩ := unwind_cell_bounds_order (w.A 0) (w.C 0) N
  have hb := w.hB
  refine ⟨N.factorial*(4^N*(w.B₀+2))*(max 1 L)^N,by positivity,?_⟩
  filter_upwards [w.iterated_bound_order i N hN] with ε pulled
  intro P u q₀ a b p z t₀ r κ d per hk hκ hp hr left right lo up y hc t ht small live v
  let g := speed κ p (angleFrom z y)
  have hg : 0 < g := (by norm_num : (0:ℝ) < 1/2).trans_le (FullCover.torus_rate hk hκ hp _).1
  have hs : t/g ∈ Ico 0 d.T := ⟨div_nonneg ht hg.le,(div_lt_iff₀ hg).mpr live⟩
  let x : X := (t,side y.val,y.val 0)
  have hu : unwind κ p z x = atLabel (t/g) y := by
    change atLabel (t/g) (Fin.cases (y.val 0) (side y.val)) = _
    rw [exact_labels]
  have angle : x.2.1 ∈ Icc 0 (fun _ => 2*Real.pi) := by
    constructor <;> intro j
    · change 0 ≤ y.val j.succ
      rw [← lo j]
      exact y.property.1 _
    · change y.val j.succ ≤ 2*Real.pi
      rw [← up j]
      exact y.property.2 _
  have normal : x.2.2 ∈ Icc (-r) r := by
    rw [← left,← right]
    exact ⟨y.property.1 0,y.property.2 0⟩
  have hy := d.sub y.property
  have hL := (inv z x hκ hp (by change |t| ≤ 4; rwa [abs_of_nonneg ht])
    angle ⟨hy.1 0,hy.2 0⟩).2
  have sm := (d.data _ hs y).1
  rw [d.clock,show speed κ p (offset z y) = g from rfl,div_mul_cancel₀ _ hg.ne'] at sm
  have atX : ContDiffAt ℝ ∞ (liftedSpacing d.q t₀) x := by
    have cos (j : Fin 2) : 0 < Real.cos (y.val j.succ-side y.val j) := by simp [side]
    simpa [x,side] using liftedSpacing_smooth (y := y.val) (z := side y.val) per cos sm
  have reps : liftAngle z (FullLeaves.Well.coords (angleFrom z y)) =
      fun j : Fin 2 => z j + Real.arcsin (Real.sin (y.val j.succ-z j)) := by
    funext j
    fin_cases j <;> rfl
  dsimp only [v]
  rw [reps]
  refine ⟨liftedSpacing_smooth (z := z) (y := y.val) per hc sm,?_⟩
  intro n hn
  rw [lifted_translate (z := z) (y := y.val) per hc t n]
  have line : ContDiffAt ℝ ∞ (d.q.J ∘ d.F) (unwind κ p z x) := hu.symm ▸ d.spacing_smooth _ hs y
  have hf := unwind_smooth hκ hp z
  have changeVar := on_closed_cell hr angle normal atX (line.comp x hf.contDiffAt)
    (d.unwind_eq hk hκ hp left right lo up) n
  apply (congrArg norm changeVar).trans_le
  exact compose_order N hf line (by positivity : 0 ≤ 4^N*(w.B₀+2)) (le_max_left 1 L)
    (fun j hj => by rw [hu]; exact pulled d _ hs y j hj)
    (fun j hj => (hL j hj).trans (le_max_right _ _)) n hn

theorem Budget.lift_bounds (w : Budget) (i : Family) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q₀ : Chart} {a b : Strip.Point 2} {p : Slope} {z : Angles} {t₀ r κ : ℝ}
      (d : Trial u q₀ t₀ i ε (fun y : Icc a b => speed κ p (offset z y)) w),
      (∀ j : Axis, Function.Periodic d.q.Φ ((2*Real.pi) • dy j)) →
      0 < κ → κ ≤ 1/12 → ‖p‖ ≤ κ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      ∀ y : Icc a b, (∀ j, 0 < Real.cos (angleFrom z y j)) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 4 → t < d.T * speed κ p (angleFrom z y) →
      let v := (t,liftAngle z (FullLeaves.Well.coords (angleFrom z y)),y.val 0)
      ContDiffAt ℝ ∞ (liftedSpacing d.q t₀) v ∧
      ∀ n : ℕ, n ≤ 4 → ‖iteratedFDeriv ℝ n (liftedSpacing d.q t₀) v‖ ≤ C :=
  w.lift_bounds_order i 4 (by decide)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
