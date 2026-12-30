import MHDFourCusp.GeneralPrior

/-!
# State displacement through the exterior and foreign strips

Every target admits at least one ray whose own label is outside the
open strip. Integrate the physical state along that single ray, even
when the target is inside a different strip. The crossing estimate
uses its signed monotone passage through the other inverse labels.
Thus the same integral controls all targets without a lower bound on
the small principal spacing.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace MHDFourCusp.MHD.General.Slice
open PlaneEquations (Point)
open Set StrongEstimate
open PlaneFlow (Below)
open PlaneRays (Profile)
open WeakEstimate (Code)
open Bootstrap (Earlier)

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {φ : ℝ → State}
    {b τ I A δ ε B L r H G : ℝ} {N n : ℕ} {z : Point}

theorem displacement (s : Slice T K U b φ N n τ I A δ ε)
    (sz : Size n I B H L ε) (co : Coeff K G) (hz : Below T z) (ht : τ ≤ z.1)
    (hl : z.1-τ ≤ L/ε) (early : Earlier U N n τ r A B ε z) :
    ‖U z - background b‖ ≤ stateCost G I B L A δ * ε := by
  obtain ⟨P,hP⟩ := s.path hz ht
  have f := s.prior hP hz hl early
  have hi := s.state _ (hP.below s.bg s.entry hz (left_mem_Icc.mpr P.order)) hP.start
  have hG := co.total_nonneg
  have hB := sz.bootstrap
  have he := sz.pos
  have hL := sz.length
  have hn : 0 ≤ pathCost G B L A δ * ε :=
    mul_nonneg (le_max_of_le_left (by unfold outsideCost; positivity)) he.le
  obtain ⟨v,hv⟩ := P.cover (right_mem_Icc.mpr P.order)
  obtain ⟨k,m,hm,path⟩ := P.partition hv
  have hc : m ≤ 8 := hm.trans (by decide)
  have hb (k : Code) (u v : ℝ) (huv : u ≤ v) (sub : Icc u v ⊆ P.region k) :
      ‖U (P.z v) - U (P.z u)‖ ≤ pathCost G B L A δ * ε := by
    cases k with
    | none =>
      exact (StrongEstimate.outside f co sz huv sub).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
    | some i =>
      exact (StrongEstimate.inside f co sz huv sub).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
  have hw := partition_sum (F := U ∘ P.z) path hb
  have hd : (m:ℝ)+1 ≤ 9 := by exact_mod_cast (show m+1 ≤ 9 by omega)
  simp only [Function.comp_apply,hP.endpoint s.bg hz] at hw
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hw.trans (mul_le_mul_of_nonneg_right hd hn)) hi).trans_eq ?_)
  unfold stateCost
  ring

end MHDFourCusp.MHD.General.Slice
end

#print axioms MHDFourCusp.MHD.General.Slice.displacement
