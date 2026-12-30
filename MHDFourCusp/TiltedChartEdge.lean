import FullCuspSine

/-!
# Bracketing the critical label by values on a single fibre

An interior low value and strict vertical bending force the two endpoint
signs. The low value need not be the minimum or a zero of the spacing.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.History
open Cusp Set
open FullCover (Angles)
open FullSine (X ea)
open FullSchur (hess)

theorem edge_of_low {f : X → ℝ} {t r k l : ℝ} {θ : Angles}
    (hk : 0 < k) (hl : l ∈ Icc (-r) r)
    (smooth : ∀ a ∈ Icc (-r) r, ContDiffAt ℝ 2 f (t,θ,a))
    (bend : ∀ a ∈ Icc (-r) r, k < hess f (t,θ,a) ea ea)
    (left : f (t,θ,l) < f (t,θ,-r)) (right : f (t,θ,l) < f (t,θ,r)) :
    fderiv ℝ f (t,θ,-r) ea < 0 ∧ 0 < fderiv ℝ f (t,θ,r) ea := by
  let F := fun a : ℝ => f (t,θ,a)
  let D := fun a : ℝ => fderiv ℝ f (t,θ,a) ea
  have line (a : ℝ) : HasDerivAt (fun u : ℝ => (t,θ,u)) ea a :=
    (hasDerivAt_const a t).prodMk ((hasDerivAt_const a θ).prodMk (hasDerivAt_id' a))
  have first (a : ℝ) (ha : a ∈ Icc (-r) r) : HasDerivAt F (D a) a :=
    ((smooth a ha).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt a (line a)
  have second (a : ℝ) (ha : a ∈ Icc (-r) r) :
      HasDerivAt D (hess f (t,θ,a) ea ea) a := by
    have d := ((smooth a ha).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
    exact ((ContinuousLinearMap.apply ℝ ℝ ea).hasFDerivAt.comp _ d.hasFDerivAt).comp_hasDerivAt
      a (line a)
  have mono := (FromGraph.branch_strict second (fun a ha => hk.trans (bend a ha))).monotoneOn
  have lo := left_mem_Icc.mpr (hl.1.trans hl.2)
  have hi := right_mem_Icc.mpr (hl.1.trans hl.2)
  constructor
  · have lt := lt_of_le_of_ne hl.1 (fun eq => left.ne (congrArg F eq.symm))
    obtain ⟨a,ha,sec⟩ := FromGraph.branch_secant first lo hl lt
    apply lt_of_not_ge
    intro bad
    have sign : 0 ≤ D a := bad.trans (mono lo ha ha.1)
    exact not_lt_of_ge ((mul_nonneg sign (sub_nonneg.mpr hl.1)).trans_eq sec.symm)
      (sub_neg.mpr left)
  · have lt := lt_of_le_of_ne hl.2 (fun eq => right.ne (congrArg F eq))
    obtain ⟨a,ha,sec⟩ := FromGraph.branch_secant first hl hi lt
    apply lt_of_not_ge
    intro bad
    have sign : D a ≤ 0 := (mono ha hi ha.2).trans bad
    exact not_lt_of_ge (sec.trans_le (mul_nonpos_of_nonpos_of_nonneg sign (sub_nonneg.mpr hl.2)))
      (sub_pos.mpr right)

end MHDFourCusp.MHD.PressureWord.Top.Joint.History
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.History.edge_of_low
