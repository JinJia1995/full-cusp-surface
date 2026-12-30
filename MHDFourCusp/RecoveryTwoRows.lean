import MHDFourCusp.RecoveryRows

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Column

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {c : Coeff ι E} {u : Dir ι → Data ι E} {e : Errors ι E}

omit [FiniteDimensional ℝ E] in
/-- Projection eliminates the derivative of the speed in the label
direction. The remaining speed terms split into state and slope terms. -/
theorem projected_one_row
    (hv : c.J • c.along (fun ν => (u ν).v) + c.M (u .a).v +
      c.J • (∑ i, c.D i (u (.y i)).v) +
      (∑ i, c.C i (∑ j, (u (.y i)).k j • c.Ri j)) +
      c.s (u .a) • c.R - c.J • (∑ i, c.s (u (.y i)) • c.Ri i) = e.v) (hR : c.ℓ c.R = 1)
    (hi : ∀ i, c.ℓ (c.Ri i) = 0) (ht : c.ℓ (u .t).v = 0) (ha : c.ℓ (u .a).v = 0) :
    c.P (c.M (u .a).v) + (c.J * c.σ) • (u .a).v =
      c.J • Normal.statePart c (tangent u) + Normal.geometryPart c (geometry u) +
        c.P e.v := by
  have hp : c.P c.R = 0 := Inverse.project_polarization (ℓ := c.ℓ.toLinearMap) hR
  have he := congrArg c.P hv
  simp only [Coeff.along, map_add, map_sub, map_smul, map_sum, hp, smul_zero,
    c.P_fixed _ ht, c.P_fixed _ ha, fun i => c.P_fixed _ (hi i), split_speed,
    add_smul, Finset.sum_add_distrib] at he
  rw [← he]
  simp only [Normal.statePart, Normal.geometryPart, Normal.slope, tangent, geometry,
    smul_add, smul_sub, smul_neg, smul_smul, map_sum, map_smul]
  abel

/-- Invert after commutation. The same operator works for every word.
The last input uses the known commuted right hand sides only. -/
theorem recovered_two_rows (gap : Normal.Gap c)
    (hv : c.J • c.along (fun ν => (u ν).v) + c.M (u .a).v +
      c.J • (∑ i, c.D i (u (.y i)).v) +
      (∑ i, c.C i (∑ j, (u (.y i)).k j • c.Ri j)) +
      c.s (u .a) • c.R - c.J • (∑ i, c.s (u (.y i)) • c.Ri i) = e.v)
    (hc : ∀ i, (u .a).w i - c.J • (u (.y i)).v -
      (∑ j, (u (.y i)).k j • c.Ri j) - (u (.y i)).j • c.V = e.compat i)
    (hi : ∀ i, c.ℓ (c.Ri i) = 0) (ht : c.ℓ (u .t).v = 0) (ha : c.ℓ (u .a).v = 0) :
    ((u .a).v,(u .a).w) = solve c (c.J • tangent u,geometry u,e.v,e.compat) := by
  let L := Normal.extended c
  change _ = Normal.stateMap c L.toLinearMap (c.J • tangent u) +
    (Normal.geometryMap c L.toLinearMap (geometry u) + (L (c.P e.v),e.compat))
  rw [map_smul, ← add_assoc]
  apply Prod.ext
  · change (u .a).v = c.J • L (Normal.statePart c (tangent u)) +
      L (Normal.geometryPart c (geometry u)) + L (c.P e.v)
    rw [← map_smul, ← map_add, ← map_add, ← projected_one_row hv gap.unit hi ht ha]
    exact (gap.extended_apply _).trans (gap.solve_left _ ha) |>.symm
  · funext i
    change (u .a).w i = c.J • (u (.y i)).v +
      (Normal.slope c (u (.y i)).k + (u (.y i)).j • c.V) + e.compat i
    rw [← hc i, Normal.slope]
    abel

end MHDFourCusp.MHD.PressureWord.Recovery

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.projected_one_row
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.recovered_two_rows
