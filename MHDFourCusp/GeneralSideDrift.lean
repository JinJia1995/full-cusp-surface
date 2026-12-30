import MHDFourCusp.GeneralSideSlice

/-!
# Both sides of a folded initial slice stay close to its own background
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel entranceClock torusProfile torusProfile_smooth entranceClock_smooth
  entranceClock_zero torusProfile_bound uniformClockCost)
open PressureRows (Chart Eigen Args Axis D db dy)
open PressureEnergy (Space Box event)
open FullBoundary (Problem Development Greatest)
open FullCover (Angles Slope)
open Cartesian (time spaceProj)
open scoped ContDiff
variable {q f : Chart} {e : Eigen} {U : State} {x : Point} {y : Space} {N m : ℕ}
    {K : Set Args} {A B C Y R s t₀ κ ε : ℝ}

open General (background fields)
open General.Slab (reference_offset reference_zone unit_word)
open Divergence (Field SolvesAt dt)
open Fiber.CollarInverse (FootData imagePoint footPrice normalized_footprint footprint_margin
  scaled_positive)
variable {b r ρ Δ c σ : ℝ} {L : ℕ} {g : Space → State} {z₀ : Space}
open Terminal.EntranceCell (scaledField)
variable {V : Field}

theorem time_variation (hv : ContDiff ℝ ∞ V) {t : ℝ} (ht : |t| < ρ) (x : Space)
    (fee : ∀ s, |s| < ρ → ‖jet [none] V (atLabel s x)‖ ≤ C) :
    dist (V (atLabel t x)) (V (atLabel 0 x)) ≤ C*|t| := by
  have der (s : ℝ) : HasDerivAt (fun u => V (atLabel u x)) (jet [none] V (atLabel s x)) s := by
    have hd : HasDerivAt (fun u => atLabel u x) dt s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const dt).add_const (Cartesian.spatial 2 x)
    exact (hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd
  have hr := (abs_nonneg t).trans_lt ht
  have h := (convex_Ioo (𝕜 := ℝ) (-ρ) ρ).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (der s).differentiableAt) (C := C)
    (fun s hs => by rw [(der s).deriv]; exact fee s (abs_lt.mpr hs))
    (show (0:ℝ) ∈ Ioo (-ρ) ρ from ⟨neg_lt_zero.mpr hr,hr⟩) (abs_lt.mp ht)
  rw [sub_zero,Real.norm_eq_abs] at h
  rw [dist_eq_norm]
  exact h

theorem Slice.folded_near (hg : Slice (fun y => g (z₀+(L:ℝ)⁻¹ • y)) m b r)
    (hv : ContDiff ℝ ∞ V) (hm : 1 ≤ m) (hC : 0 ≤ C) (hc : C*ρ < r/2)
    (trace : ∀ p, time 2 p = 0 → |Cartesian.longitudinal 2 p-0| < 1 → V p = foldedData g z₀ L p)
    (live : ∀ p ∈ CollarScaled.rectangle 0 0 ρ 1, ∀ α : Word, α.length ≤ m →
      ‖jet α (scaledField (1/8) V) p‖ ≤ C)
    {p : Point} (hp : p ∈ CollarScaled.rectangle 0 0 ρ 1) :
    V p ∈ Metric.ball (background b) r := by
  let x := spaceProj 2 p
  have ht : |time 2 p| < ρ := by simpa only [sub_zero] using hp.1
  have width (s : ℝ) : |Cartesian.longitudinal 2 (atLabel s x)-0| < 1 := by
    rw [space_axis]
    exact hp.2
  have drift := time_variation hv ht x (C := C) (by
    intro s hs
    exact unit_word hv (by decide : 1 ≤ ([none] : Word).length)
      (live _ ⟨by change |time 2 (atLabel s x)-0| < ρ; rwa [instant,sub_zero],width s⟩ [none] hm))
  have central := trace _ (instant 0 x) (width 0)
  rw [foldedData,projected] at central
  have hz := fold_mem x
  rw [Metric.mem_ball,dist_zero_right] at hz
  have h₀ := (lt_min_iff.mp (hg _ hz.le).2.1).1
  have eq : atLabel (time 2 p) x = p := reconstruct p
  rw [eq,central] at drift
  have bound := drift.trans_lt ((mul_le_mul_of_nonneg_left ht.le hC).trans_lt hc)
  exact Metric.mem_ball.mpr ((dist_triangle _ _ _).trans_lt
    ((add_lt_add bound h₀).trans_eq (add_halves r)))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.time_variation
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Slice.folded_near
