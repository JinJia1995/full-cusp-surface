import MHDFourCusp.TiltedChartClockJet
import MHDFourCusp.TiltedChartStateGerm

/-!
# Entrance prices independent of the radius of the clock pencil

The clock sees the physical parameters `ε*d` and `ε • w`.  Bound those
before composing, so that the two low orders can be priced before the
radius, the high order and the width have been chosen.  For position we
recenter separately at each sample: no bound on the absolute position
or on the absolute time of the entrance is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Topology
open FullCover (Angles Slope)
open PressureRows (Chart)
open MaterialShrink (normalUnits)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t₀ ε d A L C : ℝ} {w : Slope} {y : Strip.Point 2} {n : ℕ} {f : Point → E}

def uniformClockCost (n : ℕ) (A : ℝ) : ℝ := n.factorial * 12^n * A

theorem torusProfile_scale (z : Angles) (ε d : ℝ) (w : Slope) (x : Point) :
    ε * torusProfile z d w x = torusProfile z (ε*d) (ε • w) x := by
  unfold torusProfile FullCover.rate FullCover.qCos
  rw [real_inner_smul_left]
  ring

theorem entranceClock_scale (t₀ ε : ℝ) (z : Angles) (d : ℝ) (w : Slope) :
    entranceClock t₀ ε (torusProfile z d w) =
      entranceClock t₀ 1 (torusProfile z (ε*d) (ε • w)) := by
  funext x
  rw [entranceClock,entranceClock,one_mul,torusProfile_scale]

theorem torusProfile_flat (z : Angles) : torusProfile z 0 0 = 0 := by
  funext x
  simp [torusProfile,FullCover.rate,FullCover.qCos]

theorem entranceClock_ray (t₀ ε : ℝ) (ψ : Point → ℝ) (s : ℝ) (y : Strip.Point 2) :
    entranceClock t₀ ε ψ (atLabel s y) = atLabel (t₀+s*(1+ε*ψ (atLabel s y))) y := by
  have time : atLabel s y none = s := by simp [atLabel,Divergence.dt,Cartesian.e]
  rw [entranceClock,time,mul_add,mul_one]
  simp only [atLabel,add_smul]
  abel

/-- The original physical slope ball gives exactly the clocks in the pencil.
The same normalized vector works on every cell and at every time. -/
theorem torus_entrance_slope {p : Slope} (he : 0 < ε) (hp : ‖p‖ ≤ ε*d) :
    ‖ε⁻¹ • p‖ ≤ d ∧ ∀ (t₀ : ℝ) (z : Angles) (s : ℝ) {a b : Strip.Point 2}
      (y : Set.Icc a b), entranceClock t₀ ε (torusProfile z d (ε⁻¹ • p)) (atLabel s y) =
        atLabel (t₀+s*History.speed (ε*d) p (offset z y)) y := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he]
    exact hp
  intro t₀ z s a b y
  rw [entranceClock_ray,torusProfile_rate,smul_inv_smul₀ he.ne']
  rfl

/-- Only positive derivatives are needed, even for a large entrance time. -/
theorem torus_clock_positive_uniform_on_slice (t₀ : ℝ) (z : Angles) (he : 0 ≤ ε)
    (small : ε*d ≤ 1/12) (hw : ‖w‖ ≤ d) (y : Strip.Point 2)
    {s : ℝ} (hs : |s| ≤ 1) (j : ℕ) (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (entranceClock t₀ ε (torusProfile z d w)) (atLabel s y)‖ ≤
      3^j := by
  have hp : ‖ε • w‖ ≤ ε*d := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left hw he
  have hd := (norm_nonneg _).trans hp
  rw [entranceClock_scale]
  exact (torus_clock_positive_on_slice t₀ z zero_le_one le_rfl hp y hs j hj).trans
    (pow_le_pow_left₀ (by positivity) (by linarith only [small]) j)

theorem torus_clock_positive_uniform (t₀ : ℝ) (z : Angles) (he : 0 ≤ ε)
    (small : ε*d ≤ 1/12) (hw : ‖w‖ ≤ d) (y : Strip.Point 2)
    (j : ℕ) (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (entranceClock t₀ ε (torusProfile z d w)) (atLabel 0 y)‖ ≤
      3^j :=
  torus_clock_positive_uniform_on_slice t₀ z he small hw y (by norm_num : |(0:ℝ)| ≤ 1) j hj

/-- This estimate includes the empty word and has no dependence on `d`. -/
theorem torus_clock_jet_uniform_on_slice {s : ℝ} (z : Angles) (he : 0 ≤ ε)
    (small : ε*d ≤ 1/12) (hw : ‖w‖ ≤ d) (hs : |s| ≤ 1)
    (hf : ContDiffAt ℝ ∞ f (entranceClock t₀ ε (torusProfile z d w) (atLabel s y)))
    (bound : ∀ α : Word, α.length ≤ n →
      ‖jet α f (entranceClock t₀ ε (torusProfile z d w) (atLabel s y))‖ ≤ A)
    (β : Word) (hβ : β.length ≤ n) :
    ‖jet β (f ∘ entranceClock t₀ ε (torusProfile z d w)) (atLabel s y)‖ ≤
      uniformClockCost n A := by
  rw [uniformClockCost,show (12:ℝ) = 4*3 by norm_num,mul_pow,
    show (n.factorial : ℝ) * (4^n * 3^n) * A = n.factorial * (4^n*A) * 3^n by ring]
  exact clock_comp_jet (D := 3) (entranceClock_smooth _ _ (torusProfile_smooth z d w))
    hf (by norm_num) bound
    (fun j hj _ => torus_clock_positive_uniform_on_slice t₀ z he small hw y hs j hj) β hβ

theorem torus_clock_jet_uniform (z : Angles) (he : 0 ≤ ε) (small : ε*d ≤ 1/12)
    (hw : ‖w‖ ≤ d) (hf : ContDiffAt ℝ ∞ f (atLabel t₀ y))
    (bound : ∀ α : Word, α.length ≤ n → ‖jet α f (atLabel t₀ y)‖ ≤ A)
    (β : Word) (hβ : β.length ≤ n) :
    ‖jet β (f ∘ entranceClock t₀ ε (torusProfile z d w)) (atLabel 0 y)‖ ≤
      uniformClockCost n A := by
  refine torus_clock_jet_uniform_on_slice z he small hw (by norm_num : |(0:ℝ)| ≤ 1)
    ?_ ?_ β hβ
  · rwa [entranceClock_zero]
  · rwa [entranceClock_zero]

theorem jet_sub_constant_of_pos (f : Point → E) (c : E) (β : Word) (hb : 0 < β.length) :
    jet β (fun x => f x - c) = jet β f := by
  cases β with
  | nil => simp at hb
  | cons i α =>
    have eq : step i (fun x => f x - c) = step i f := by
      funext x
      exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (f := f) (x := x) c) _
    rw [jet_cons,jet_cons,eq]

/-- No zero-order hypothesis, in particular for the longitudinal position. -/
theorem torus_clock_jet_uniform_of_pos_on_slice {s : ℝ} (z : Angles) (he : 0 ≤ ε)
    (small : ε*d ≤ 1/12) (hw : ‖w‖ ≤ d) (hs : |s| ≤ 1)
    (hf : ContDiffAt ℝ ∞ f (entranceClock t₀ ε (torusProfile z d w) (atLabel s y)))
    (bound : ∀ α : Word, α.length ≤ n → 0 < α.length →
      ‖jet α f (entranceClock t₀ ε (torusProfile z d w) (atLabel s y))‖ ≤ A)
    (β : Word) (hβ : β.length ≤ n) (pos : 0 < β.length) :
    ‖jet β (f ∘ entranceClock t₀ ε (torusProfile z d w)) (atLabel s y)‖ ≤
      uniformClockCost n A := by
  let v := entranceClock t₀ ε (torusProfile z d w) (atLabel s y)
  let c := f v
  have hA := (norm_nonneg _).trans (bound β hβ pos)
  have recentered (α : Word) (hα : α.length ≤ n) :
      ‖jet α (fun x => f x - c) v‖ ≤ A := by
    by_cases ha : 0 < α.length
    · rw [jet_sub_constant_of_pos _ _ α ha]
      exact bound α hα ha
    have empty : α = [] := List.length_eq_zero_iff.mp (by omega)
    subst α
    change ‖f v - f v‖ ≤ A
    rwa [sub_self,norm_zero]
  rw [← jet_sub_constant_of_pos _ c β pos]
  exact torus_clock_jet_uniform_on_slice z he small hw hs (hf.sub contDiffAt_const)
    recentered β hβ

theorem torus_clock_jet_uniform_of_pos (z : Angles) (he : 0 ≤ ε) (small : ε*d ≤ 1/12)
    (hw : ‖w‖ ≤ d) (hf : ContDiffAt ℝ ∞ f (atLabel t₀ y))
    (bound : ∀ α : Word, α.length ≤ n → 0 < α.length → ‖jet α f (atLabel t₀ y)‖ ≤ A)
    (β : Word) (hβ : β.length ≤ n) (pos : 0 < β.length) :
    ‖jet β (f ∘ entranceClock t₀ ε (torusProfile z d w)) (atLabel 0 y)‖ ≤
      uniformClockCost n A := by
  refine torus_clock_jet_uniform_of_pos_on_slice z he small hw (by norm_num : |(0:ℝ)| ≤ 1)
    ?_ ?_ β hβ pos
  · rwa [entranceClock_zero]
  · rwa [entranceClock_zero]

variable {q q₀ : Chart}

/-- Normalized low words use the independent quadratic residual estimate.
The physical state germ may be taken from a different pressure chart. -/
theorem torus_clock_normalized_jet (z : Angles) (he : 0 < ε) (he₁ : ε ≤ 1)
    (small : ε*d ≤ 1/12) (hw : ‖w‖ ≤ d) (h : Smooth q (atLabel t₀ y))
    (germ : state q =ᶠ[𝓝 (atLabel t₀ y)] state q₀)
    (ordinary : ∀ α : Word, α.length ≤ n → ‖jet α (state q₀) (atLabel t₀ y)‖ ≤ L)
    (residual : ∀ α : Word, α.length ≤ n →
      ‖(jet α (state q₀) (atLabel t₀ y)).2.2‖ ≤ (C+1)*ε^2)
    (β : Word) (hβ : β.length ≤ n) :
    ‖jet β (normalUnits ε ∘ (state q ∘ entranceClock t₀ ε (torusProfile z d w)))
      (atLabel 0 y)‖ ≤ uniformClockCost n (max L (C+1)) :=
  torus_clock_jet_uniform z he.le small hw (normalized_entry_smooth ε h)
    (fun α ha => normalized_entry_jet he he₁ germ α (ordinary α ha) (residual α ha)) β hβ

/-- The same entrance gives a low price independent of the high order,
and a separate ordinary price for every word used by the initial mass.
Only the actual meeting and physical solution germ are required. -/
theorem uniform_clock_entrance (z : Angles) (he : 0 < ε) (he₁ : ε ≤ 1)
    (small : ε*d ≤ 1/12) (hw : ‖w‖ ≤ d)
    (row : q.e = q₀.e) (meet : q.Φ (atLabel t₀ y) = q₀.Φ (atLabel t₀ y))
    (h : Smooth q (atLabel t₀ y)) (h₀ : Smooth q₀ (atLabel t₀ y))
    (field : q.u =ᶠ[𝓝 (q.graph (atLabel t₀ y))] q₀.u)
    (low : ∀ α : Word, α.length ≤ 13 → ‖jet α (state q₀) (atLabel t₀ y)‖ ≤ L)
    (residual : ∀ α : Word, α.length ≤ 13 →
      ‖(jet α (state q₀) (atLabel t₀ y)).2.2‖ ≤ (C+1)*ε^2)
    (ordinary : ∀ α : Word, α.length ≤ n → ‖jet α (state q₀) (atLabel t₀ y)‖ ≤ A)
    (position : ∀ α : Word, α.length ≤ n+1 → 0 < α.length →
      |jet α q₀.Φ (atLabel t₀ y)| ≤ A) :
    let F := entranceClock t₀ ε (torusProfile z d w)
    let B₀ := uniformClockCost 13 (max L (C+1))
    (∀ β : Word, β.length ≤ 2 →
      ‖jet β (normalUnits ε ∘ (state q ∘ F)) (atLabel 0 y)‖ ≤ B₀) ∧
    (∀ β : Word, β.length ≤ 13 →
      ‖jet β (normalUnits ε ∘ (state q ∘ F)) (atLabel 0 y)‖ ≤ B₀) ∧
    (∀ β : Word, β.length ≤ n →
      ‖jet β (state q ∘ F) (atLabel 0 y)‖ ≤ uniformClockCost n A) ∧
    (∀ β : Word, β.length ≤ n+1 → 0 < β.length →
      |jet β (q.Φ ∘ F) (atLabel 0 y)| ≤ uniformClockCost (n+1) A) := by
  have germ := state_germ_at_meeting row meet h h₀ field
  have pos := chart_germ_at_meeting (by rw [row]) h h₀ meet field
  have paid := torus_clock_normalized_jet z he he₁ small hw h germ low residual
  refine ⟨fun β hb => paid β (hb.trans (by decide)),paid,?_,?_⟩
  · intro β hb
    refine torus_clock_jet_uniform z he.le small hw h.packed ?_ β hb
    intro α ha
    rw [(jet_congr germ α).eq_of_nhds]
    exact ordinary α ha
  · intro β hb hp
    rw [← Real.norm_eq_abs]
    refine torus_clock_jet_uniform_of_pos z he.le small hw h.graph ?_ β hb hp
    intro α ha hpos
    rw [(jet_congr pos α).eq_of_nhds,Real.norm_eq_abs]
    exact position α ha hpos

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.uniform_clock_entrance
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.torus_entrance_slope
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.torus_clock_jet_uniform_of_pos_on_slice
