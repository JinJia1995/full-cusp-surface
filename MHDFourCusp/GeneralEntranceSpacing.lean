import MHDFourCusp.GeneralEntranceChart

/-!
# Pressure identity, inverse derivative and actual spacing in the clock chart
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}

variable {m : ℝ} {q : Point}


def planeGap (i : Family) (b ε a r : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) := Commuted.L (planePosition i b ε a r d U z)

variable (h : Inlet c i b ε w r B J t a x d R U z N)
include h

theorem Inlet.jac_pos (hq : q ∈ opening J r t) :
    0 < jac i b ε U (pressureMap i b ε a r d U z q) :=
  (half_pos (ratio_pos i d)).trans_le (h.jac_bounds hq).1

theorem Inlet.pressure_value (hq : q ∈ opening J r t) :
    Pressure.row (ε*gauge i b) (planeState i b ε a r d U z q-z) = q.2 := by
  rw [Pressure.row,ContinuousLinearMap.smul_apply,smul_eq_mul,← div_eq_inv_mul,
    map_sub,coord_apply,coord_apply]
  exact (h.leaf (Ioo_subset_Ico_self hq.1) hq.2).2.2.1

theorem Inlet.derivative (hq : q ∈ opening J r t) :
    let y := pressureMap i b ε a r d U z q
    HasDerivAt (fun m => originalLabel i b ε a r d U z (q.1,m))
      (jac i b ε U y)⁻¹ q.2 := by
  intro y
  let f := originalLabel i b ε a r d U z
  let g := fun m => f (q.1,m)
  have ds : DifferentiableAt ℝ f (q.1,q.2) :=
    (h.label_smooth hq).differentiableAt (by simp)
  have dy : HasDerivAt g (fderiv ℝ f q (0,1)) q.2 :=
    ds.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ q.1).prodMk (hasDerivAt_id _))
  have dj : HasDerivAt (fun m => mark i b ε U z (q.1,m))
      (jac i b ε U y) (g q.2) :=
    mark_derivative h.bg (h.original hq).2.1 z
  have eq : id =ᶠ[𝓝 q.2] (fun m => mark i b ε U z (q.1,m)) ∘ g := by
    filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const hq.2] with m hm
    exact (h.leaf (Ioo_subset_Ico_self hq.1) hm).2.2.1.symm
  have unit := ((dj.comp q.2 dy).congr_of_eventuallyEq eq).unique (hasDerivAt_id _)
  exact dy.congr_deriv (eq_inv_of_mul_eq_one_right unit)

theorem Inlet.map_derivative (hq : q ∈ opening J r t) :
    HasDerivAt (fun m => pressureMap i b ε a r d U z (q.1,m))
      (0,(jac i b ε U (pressureMap i b ε a r d U z q))⁻¹) q.2 :=
  (hasDerivAt_const q.2 q.1).prodMk (h.derivative hq)

theorem Inlet.spacing_formula (hq : q ∈ opening J r t) :
    let y := pressureMap i b ε a r d U z q
    planeGap i b ε a r d U z q = spacing (X U i) y / jac i b ε U y := by
  intro y
  have dg := ((h.original hq).2.1.characteristic.diff.hasFDerivAt).comp_hasDerivAt q.2
    (h.map_derivative hq)
  have df := ((h.smooth hq).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  apply (df.unique dg).trans
  change fderiv ℝ (X U i) y (0,(jac i b ε U y)⁻¹) = _
  rw [show ((0,(jac i b ε U y)⁻¹) : Point) = (jac i b ε U y)⁻¹ • ((0,1) : Point) by
    ext <;> simp,map_smul,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem Inlet.spacing_pos (hq : q ∈ opening J r t) : 0 < planeGap i b ε a r d U z q := by
  rw [h.spacing_formula hq]
  exact div_pos (h.original hq).2.2.1 (h.jac_pos hq)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Inlet.jac_pos
#print axioms MHDFourCusp.MHD.General.Inlet.pressure_value
#print axioms MHDFourCusp.MHD.General.Inlet.derivative
#print axioms MHDFourCusp.MHD.General.Inlet.map_derivative
#print axioms MHDFourCusp.MHD.General.Inlet.spacing_formula
#print axioms MHDFourCusp.MHD.General.Inlet.spacing_pos
