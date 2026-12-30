import MHDFourCusp.TiltedRestart27Reorder

/-!
# Uniform pressure words at physical times on a supporting ray

The time derivatives here are taken before the tilted clock is
inserted. The transverse derivatives are also at fixed physical
time. The closed-cell identity is essential at the two angular seams.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles Slope)
open FullSine (X)
open PressureRows (Chart Axis dy)
open CartesianEnergy (perturbedProblem)
open History (speed)
open scoped ContDiff

theorem Budget.unwound (w : Budget) (i : Family) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r : ℝ} {p : Slope} {z : Angles}
      (d : Trial u q₀ t₀ i ε (fun y : Icc a b => speed κ p (offset z y)) w),
      0 < κ → κ ≤ 1/12 → ‖p‖ ≤ κ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      ∀ y : Icc a b, speed κ p (offset z y) = 1 → ∀ s ∈ Ico 0 d.T, s ≤ 4 →
      ∀ β : Word, β.length ≤ 12 →
        ‖jet β (state d.q) (d.F (atLabel s y))‖ ≤ C := by
  obtain ⟨L,_,inv⟩ := unwind_cell_bounds_order (w.A 0) (w.C 0) 12
  have hb := w.hB
  refine ⟨(Nat.factorial 12:ℝ)*(4^12*(w.B₀+2))*(max 1 L)^12,by positivity,?_⟩
  filter_upwards [w.packed_bound i] with ε price
  intro ξ u q₀ a b t₀ κ r p z d hk hκ hp hr left right lo up y unit s hs small β hβ
  let x := (s,Lifted.side y.val,y.val 0)
  let U := unwind κ p z
  have point : Lifted.point t₀ x = d.F (atLabel s y) := by
    rw [d.clock,unit,mul_one]
    exact Lifted.direct t₀ s y
  have actual := (d.data s hs y).1.packed
  have line := (d.data s hs y).2.2.2.1.self_of_nhds
  have smooth : ContDiffAt ℝ ∞ (Lifted.lift t₀ (state d.q)) x := by
    rw [← point] at actual
    exact actual.comp _ (Lifted.point_smooth t₀).contDiffAt
  have normal : x.2.2 ∈ Icc (-r) r := by
    rw [← left,← right]
    exact ⟨y.property.1 0,y.property.2 0⟩
  have angle : x.2.1 ∈ Icc 0 (fun _ => 2*Real.pi) := by
    constructor <;> intro j
    · change 0 ≤ y.val j.succ
      rw [← lo j]
      exact y.property.1 _
    · change y.val j.succ ≤ 2*Real.pi
      rw [← up j]
      exact y.property.2 _
  have unwind_eq : U x = atLabel s y := by
    have labels : (Fin.cases (y.val 0) (Lifted.side y.val) : Strip.Point 2) = y.val := by
      funext j
      cases j using Fin.cases <;> rfl
    change atLabel (s / speed κ p (offset z y))
      (Fin.cases (y.val 0) (Lifted.side y.val)) = _
    rw [unit,div_one,labels]
  rw [← unwind_eq] at line
  have hU : ContDiff ℝ ∞ U := unwind_smooth hκ hp z
  have changeVar := on_closed_cell_normed hr angle normal smooth (line.comp x hU.contDiffAt)
    (Lifted.unwind_read d (state d.q) hk hκ hp left right lo up) β.length
  refine (Lifted.word_norm actual β).trans ?_
  rw [← point,← Lifted.norm_lift,changeVar]
  have hy := d.sub y.property
  have hL := (inv z x hκ hp (by change |s| ≤ 4; rwa [abs_of_nonneg hs.1])
    angle ⟨hy.1 0,hy.2 0⟩).2
  refine compose_order_normed 12 hU line (by positivity : 0 ≤ 4^12*(w.B₀+2))
    (le_max_left 1 L) ?_ (fun j hj => (hL j hj).trans (le_max_right _ _)) β.length hβ
  intro j hj
  refine (iterated_norm_of_cartesian_words (by positivity : 0 ≤ w.B₀+2) line j ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj) (by positivity))
  intro α ha
  rw [unwind_eq]
  exact price d s hs y α (ha.trans_le hj)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.unwound
