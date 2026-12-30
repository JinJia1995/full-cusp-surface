import MHDFourCusp.RecoveryRows
import LocalState
import UniformTest

/-!
# Uniform constants for the recovered row

Use compactness only for the undifferentiated coefficients. The bounds
remain valid when the compact set meets J = 0. The terms with the highest
derivatives are controlled by the two actual quadratic forms.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Column
open StripNorm (column geoCost columnCost)
open scoped Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem square [FiniteDimensional ℝ E]
    {c : Coeff ι E} {u : Dir ι → Data ι E} {e : Errors ι E}
    (gap : Normal.Gap c) (hr : Raw c u e)
    (hi : ∀ i, c.ℓ (c.Ri i) = 0) (ht : c.ℓ (u .t).v = 0) (ha : c.ℓ (u .a).v = 0)
    (hj : 0 ≤ c.J) (hu : c.J ≤ 1) {B : ℝ} (hb : ‖solve c‖ ≤ B) :
    ‖((u .a).v,(u .a).w)‖^2 ≤ B^2 *
      (c.J * ‖((u .t).v,(u .t).w)‖^2 +
        (∑ i, c.J * ‖((u (.y i)).v,(u (.y i)).w)‖^2) +
        (∑ i, ‖((u (.y i)).j,(u (.y i)).k)‖^2) + ‖(e.v,e.compat)‖^2) := by
  rw [recovered gap hr hi ht ha, ← Finset.mul_sum, ← mul_add, add_assoc]
  exact (Equivalence.op_sq (pow_le_pow_left₀ (norm_nonneg _) hb 2) _).trans
    (mul_le_mul_of_nonneg_left (input_sq hj hu (tangent u) (geometry u) (e.v,e.compat))
      (sq_nonneg _))

variable {b : Normal.Symbols ι E} {K W : Set (Frame.Q ι E)}

/-- The allowed shift and the operator norm bound depend only on the
compact range. Neither depends on the order of the commuted equation. -/
theorem uniform_solve [DecidableEq ι] [FiniteDimensional ℝ E]
    (h : NormalRows.Region b K W) :
    ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∀ z ∈ K,
      |(b.coeff z).J * (b.coeff z).σ| ≤ δ →
      Nonempty (Normal.Gap (b.coeff z)) ∧ ‖solve (b.coeff z)‖ ≤ B := by
  have reg (z) (hz : z ∈ K) := h.smooth z (h.inside hz)
  obtain ⟨δ,hδ,hh⟩ := b.compact_gap h.compact reg h.simple
  letI : CompactSpace K := isCompact_iff_compactSpace.mp h.compact
  let f (z : K) := |(b.coeff z.val).J * (b.coeff z.val).σ|
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hs := (reg _ z.property).smooth
    exact (hs.J.continuousAt.mul hs.σ.continuousAt).abs.comp continuous_subtype_val.continuousAt
  have hk : IsCompact {z : K | f z ≤ δ/2} := (isClosed_le hf continuous_const).isCompact
  have hc : ContinuousOn (fun z : K => solve (b.coeff z.val)) {z : K | f z ≤ δ/2} := by
    intro z hz
    obtain ⟨g⟩ := hh _ z.property hz
    exact ((solve_smooth (reg _ z.property).smooth g).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨δ/2,half_pos hδ,max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun z hz hsmall => ⟨hh z hz hsmall,(hB ⟨z,hz⟩ hsmall).trans (le_max_left _ _)⟩⟩

variable {c : Coeff ι E} {δ M L : ℝ} {A : LocalEnergy.Form E}

/-- Top state and geometric densities control the two different inputs
of the solved equation. Only the first comparison needs the factor J. -/
theorem columns (w : Frame.Q ι E)
    (h : Equivalence.Bounds c δ M) (hl : Equivalence.Lower c δ) (hd : 0 < δ)
    (hf : ∀ v, Equivalence.Compare L (A v v) (‖v‖^2))
    (hj : 0 < c.J) (hr : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0)
    (hi : ∀ i, c.ℓ (c.Ri i) = 0)
    (hv : c.ℓ w.2.2.1 = 0) (hw : ∀ i, c.ℓ (w.2.2.2 i) = 0) :
    c.J * ‖w.2.2‖^2 ≤ L * columnCost M *
      (c.J * Coupling.square A (c.Z (column w)) (Corrected.B c (column w))) ∧
    ‖w.2.1‖^2 ≤ geoCost M * L *
      Coupling.square A (Geometric.Gₐ c (column w)) (Geometric.Gᵢ c (column w)) := by
  constructor
  · have he := (LocalState.metric hf (c.Z (column w)) (Corrected.B c (column w))).trans
      (Equivalence.equivtop (u := column w) h hd hl hj hr hV hv hw)
    rw [mul_left_comm (L * columnCost M)]
    apply mul_le_mul_of_nonneg_left _ hj.le
    refine (StripNorm.pair_sq w.2.2).trans
      ((add_le_add le_rfl (StripNorm.array_sq w.2.2.2)).trans ?_)
    exact (le_add_of_nonneg_right (div_nonneg (Equivalence.sq_nonnegative _) (sq_nonneg _))).trans
      he.reverse
  · have he := LocalState.metric hf (Geometric.Gₐ c (column w)) (Geometric.Gᵢ c (column w))
    have hg : ‖w.2.1‖^2 ≤ StripNorm.geo w := by
      refine (StripNorm.pair_sq w.2.1).trans (add_le_add ?_ (StripNorm.array_sq w.2.1.2))
      rw [Real.norm_eq_abs, sq_abs]
      exact le_rfl
    rw [mul_assoc]
    exact (hg.trans (StripNorm.geo_le_gcols w h hr hV hv hw hi)).trans
      (mul_le_mul_of_nonneg_left he.reverse (zero_le_one.trans (StripNorm.geoCost_one h.one)))

end MHDFourCusp.MHD.PressureWord.Recovery
end
