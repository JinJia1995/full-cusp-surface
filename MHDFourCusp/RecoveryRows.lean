import SmoothRows
import GeometricSquares

/-!
# Recovering the normal derivative after commutation

For a word β we apply the projected inverse to the rows already commuted
by β. This keeps the source in precisely the form used by the energy.
Only the time and transverse derivatives of (V,W) are multiplied by J.
The inverse acts on ker ℓ and is smooth even at J = 0.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Column
open scoped ContDiff

abbrev Input (ι E : Type*) :=
  Normal.Tangent ι E × (ι → Normal.Geometry ι) × Normal.State ι E

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Inputs are the tangential state derivatives with their spacing factor,
the transverse geometry derivatives, and the V and compatibility sources. -/
def solve (c : Coeff ι E) : Input ι E →L[ℝ] Normal.State ι E :=
  let L := Normal.extended c
  (Normal.stateMap c L.toLinearMap).toContinuousLinearMap.coprod
    ((Normal.geometryMap c L.toLinearMap).toContinuousLinearMap.coprod
      ((L.comp c.P).prodMap (ContinuousLinearMap.id ℝ (ι → E))))

theorem solve_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : X → Coeff ι E} {q : X → Normal.Model ι E} {x : X}
    (hs : Normal.SmoothAt c q x) (gap : Normal.Gap (c x)) :
    ContDiffAt ℝ ∞ (fun z => solve (c z)) x := by
  apply Normal.smooth_operator
  rintro ⟨t,g,v,w⟩
  exact (hs.stateMap gap t).add ((hs.geometryMap gap g).add
    (((hs.extended gap).clm_apply (hs.proj.clm_apply contDiffAt_const)).prodMk contDiffAt_const))

variable {c : Coeff ι E} {u : Dir ι → Data ι E} {e : Errors ι E}

def tangent (u : Dir ι → Data ι E) : Normal.Tangent ι E :=
  (((u .t).v,(u .t).w),fun i => ((u (.y i)).v,(u (.y i)).w))

def geometry (u : Dir ι → Data ι E) (i : ι) : Normal.Geometry ι :=
  ((u (.y i)).j,(u (.y i)).k)

omit [FiniteDimensional ℝ E] in
theorem split_speed (v : Data ι E) :
    c.s v = Normal.sigmaK c v.k + Normal.sigmaH c (v.v,v.w) := by
  simp only [Coeff.s, Normal.sigmaK, Normal.sigmaH, map_sum, map_smul, smul_eq_mul,
    mul_comm (v.k _), sub_eq_add_neg]

omit [FiniteDimensional ℝ E] in
/-- Projection eliminates the derivative of the speed in the label
direction. The remaining speed terms split into state and slope terms. -/
theorem projected (hr : Raw c u e) (hR : c.ℓ c.R = 1)
    (hi : ∀ i, c.ℓ (c.Ri i) = 0) (ht : c.ℓ (u .t).v = 0) (ha : c.ℓ (u .a).v = 0) :
    c.P (c.M (u .a).v) + (c.J * c.σ) • (u .a).v =
      c.J • Normal.statePart c (tangent u) + Normal.geometryPart c (geometry u) +
        c.P e.v := by
  have hp : c.P c.R = 0 := Inverse.project_polarization (ℓ := c.ℓ.toLinearMap) hR
  have he := congrArg c.P hr.v
  simp only [Coeff.along, map_add, map_sub, map_smul, map_sum, hp, smul_zero,
    c.P_fixed _ ht, c.P_fixed _ ha, fun i => c.P_fixed _ (hi i), split_speed,
    add_smul, Finset.sum_add_distrib] at he
  rw [← he]
  simp only [Normal.statePart, Normal.geometryPart, Normal.slope, tangent, geometry,
    smul_add, smul_sub, smul_neg, smul_smul, map_sum, map_smul]
  abel

/-- Invert after commutation. The same operator works for every word.
The last input uses the known commuted right hand sides only. -/
theorem recovered (gap : Normal.Gap c) (hr : Raw c u e)
    (hi : ∀ i, c.ℓ (c.Ri i) = 0) (ht : c.ℓ (u .t).v = 0) (ha : c.ℓ (u .a).v = 0) :
    ((u .a).v,(u .a).w) = solve c (c.J • tangent u,geometry u,e.v,e.compat) := by
  let L := Normal.extended c
  change _ = Normal.stateMap c L.toLinearMap (c.J • tangent u) +
    (Normal.geometryMap c L.toLinearMap (geometry u) + (L (c.P e.v),e.compat))
  rw [map_smul, ← add_assoc]
  apply Prod.ext
  · change (u .a).v = c.J • L (Normal.statePart c (tangent u)) +
      L (Normal.geometryPart c (geometry u)) + L (c.P e.v)
    rw [← map_smul, ← map_add, ← map_add, ← projected hr gap.unit hi ht ha]
    exact (gap.extended_apply _).trans (gap.solve_left _ ha) |>.symm
  · funext i
    change (u .a).w i = c.J • (u (.y i)).v +
      (Normal.slope c (u (.y i)).k + (u (.y i)).j • c.V) + e.compat i
    rw [← hr.compat i, Normal.slope]
    abel

omit [FiniteDimensional ℝ E] in
theorem input_sq {J : ℝ} (hj : 0 ≤ J) (hu : J ≤ 1) (v : Normal.Tangent ι E)
    (g : ι → Normal.Geometry ι) (s : Normal.State ι E) :
    ‖(J • v,g,s)‖^2 ≤
      J * (‖v.1‖^2 + ∑ i, ‖v.2 i‖^2) + ((∑ i, ‖g i‖^2) + ‖s‖^2) := by
  refine (StripNorm.pair_sq (J • v,g,s)).trans (add_le_add ?_ ?_)
  · exact (StripNorm.spacing_smul_sq hj hu v).trans
      (mul_le_mul_of_nonneg_left ((StripNorm.pair_sq v).trans
        (add_le_add le_rfl (StripNorm.array_sq v.2))) hj)
  · exact (StripNorm.pair_sq (g,s)).trans (add_le_add (StripNorm.array_sq g) le_rfl)

end MHDFourCusp.MHD.PressureWord.Recovery
end
