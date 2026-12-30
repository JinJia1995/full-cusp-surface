import MHDFourCusp.SmallDensity
import MHDFourCusp.RecoverySolveNormalized
import MHDFourCusp.Recovery

/-! Normal recovery on a valid pressure slice uses the scaled
geometric input. Its cost depends on the unit test and unit inverse. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Set
open PressureRows (Chart Eigen)
open scoped BigOperators

theorem actual_estimate_in_geometry_units {q : Chart} {x : Point}
    {e : Eigen} {ε B M L : ℝ} {K : Set Q}
    (he : ε ≠ 0) (heq : q.e = e.scaled ε) (hx : Smooth q x)
    (hj : q.J x ≤ 1)
    (test : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hk : LowerMatrix.normalized ε (state q x) ∈ K)
    (gap : Normal.Gap (Top.c q x))
    (hi : ‖solve ((symbols e).coeff (LowerMatrix.normalized ε (state q x)))‖ ≤ B)
    (β : Word) :
    normalSq q β x ≤ B^2 *
      (stateCost M L * (Top.current q (none :: β) .t x +
        ∑ i, Top.current q (sideIndex i :: β) .t x) +
       geoCost M L * (∑ i, Geometry.current q (sideIndex i :: β) .t x) +
       lowerSq q β x) := by
  let z := LowerMatrix.normalized ε (state q x)
  let c := (symbols e).coeff z
  have hc : Top.c q x = SmallFrozen.scaleCoeff ε c :=
    SmallDensity.chart_coeff he heq (test.regular _ hk)
  obtain ⟨δ,hδ,htest⟩ := test.estimates
  obtain ⟨hu,hl⟩ := htest _ hk hx.valid.positive.le hj
  have hf := test.form _ hk
  have label (v : State) : (SmallFrozen.scaleCoeff ε c).ℓ (ε • v) = c.ℓ v := by
    change ε⁻¹ * c.ℓ (ε • v) = _
    rw [map_smul, smul_eq_mul, inv_mul_cancel_left₀ he]
  have unscale (v : State) (hv : (SmallFrozen.scaleCoeff ε c).ℓ v = 0) : c.ℓ v = 0 :=
    (mul_eq_zero.mp (show ε⁻¹ * c.ℓ v = 0 from hv)).resolve_left (inv_ne_zero he)
  have hR : (Top.c q x).ℓ (Top.c q x).R = 1 := hx.valid.base.normalized
  have hV : (Top.c q x).ℓ (Top.c q x).V = 0 := hx.valid.base.residual
  have hRi : ∀ i, (Top.c q x).ℓ ((Top.c q x).Ri i) = 0 := fun i => (hx.valid.slope i).1
  rw [hc] at hR hV hRi
  have hcols (α : Word) :
      q.J x * ‖(jet α (state q) x).2.2‖^2 ≤ stateCost M L * Top.current q α .t x ∧
      ‖ε • (jet α (state q) x).2.1‖^2 ≤ geoCost M L * Geometry.current q α .t x := by
    let w := jet α (state q) x
    have hv : (Top.c q x).ℓ w.2.2.1 = 0 := hx.gauge_V α
    have hw : ∀ j, (Top.c q x).ℓ (w.2.2.2 j) = 0 := hx.gauge_W α
    rw [hc] at hv hw
    have h := columns (SmallDensity.scaled ε w) hu hl hδ hf
      hx.valid.positive ((label c.R).symm.trans hR) ((label c.V).symm.trans hV)
      (fun i => (label (c.Ri i)).symm.trans (hRi i))
      (unscale _ hv) (fun i => unscale _ (hw i))
    rw [← SmallDensity.Z_eq ε c w, ← SmallDensity.B_eq ε c w,
      ← SmallDensity.Ga_eq ε c w, ← SmallDensity.Gi_eq ε c w] at h
    rw [Top.density, Geometry.density]
    change _ ≤ stateCost M L * (q.J x * Coupling.square (Top.A q x)
      ((Top.c q x).Z (StripNorm.column w)) (Corrected.B (Top.c q x) (StripNorm.column w))) ∧
      _ ≤ geoCost M L * Coupling.square (Top.A q x)
        (Geometric.Gₐ (Top.c q x) (StripNorm.column w)) (Geometric.Gᵢ (Top.c q x) (StripNorm.column w))
    rw [hc]
    exact h
  let u := derivatives q β x
  let w := lower q β x
  have hsolve : normal q β x = solve c (q.J x • tangent u, ε • geometry u, w) := by
    rw [formula hx gap, hc, solve_scaleCoeff_apply he]
  have hs := (Equivalence.op_sq (pow_le_pow_left₀ (norm_nonneg _) hi 2)
    (q.J x • tangent u, ε • geometry u, w)).trans
    (mul_le_mul_of_nonneg_left (input_sq hx.valid.positive.le hj
      (tangent u) (ε • geometry u) w) (sq_nonneg B))
  unfold normalSq
  rw [hsolve]
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg B))
  rw [mul_add (q.J x), Finset.mul_sum, mul_add (stateCost M L),
    Finset.mul_sum, Finset.mul_sum]
  exact (add_le_add (add_le_add (hcols (none :: β)).1
    (Finset.sum_le_sum fun i _ => (hcols (sideIndex i :: β)).1))
    (add_le_add (Finset.sum_le_sum fun i _ => (hcols (sideIndex i :: β)).2) le_rfl)).trans_eq (by unfold w lowerSq; ring)

end MHDFourCusp.MHD.PressureWord.Recovery
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.actual_estimate_in_geometry_units
