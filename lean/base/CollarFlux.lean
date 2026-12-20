import GeoChart
import FluxContinuous

/-!
# Uniform control of the label flux on a regular collar

At a fixed graph value the two fluxes are quadratic in the commuted
difference. We first bound their sum on the closed unit ball of increments.
Only the corrected state columns need the positive lower bound on spacing.
The resulting constant is uniform in the graph, derivative word and chart.
-/

namespace Cusp.StripNorm
open Frame Chain Column Geometric LocalEnergy
open scoped ContDiff
noncomputable section

/-- Return from the unit ball to an arbitrary increment, including zero. -/
theorem quadratic_ball_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → ℝ) (hF : ∀ (u : V) (r : ℝ), F (r • u) = r ^ 2 * F u)
    {C : ℝ} (hb : ∀ v ∈ Metric.closedBall (0 : V) 1, |F v| ≤ C) (u : V) :
    |F u| ≤ C * ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · subst u
    have he := hF 0 0
    simp only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
    simp [he]
  let v := ‖u‖⁻¹ • u
  have he : ‖u‖ • v = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) u
  have hv : v ∈ Metric.closedBall (0 : V) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  calc
    |F u| = |F (‖u‖ • v)| := by rw [he]
    _ = ‖u‖ ^ 2 * |F v| := by rw [hF, abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ C * ‖u‖ ^ 2 := (mul_le_mul_of_nonneg_left (hb v hv) (sq_nonneg _)).trans_eq
      (mul_comm _ _)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Both label fluxes use the same value of the symmetrizer and the
same increment. Keeping them together preserves the sign of their sum. -/
def collarPair (c : Coeff ι E) (A : Form E) (u : Q ι E) : ℝ :=
  let F := ColumnFlux.matrix c A .a
  let w := column u
  (F (c.Z w) (c.Z w) + ∑ i, F (Corrected.B c w i) (Corrected.B c w i)) +
    GeoFlux.flux c A w .a

theorem collarPair_smul (c : Coeff ι E) (A : Form E) (u : Q ι E) (r : ℝ) :
    collarPair c A (r • u) = r ^ 2 * collarPair c A u := by
  have hy (i : ι) : c.Y (column (r • u)) i = r • c.Y (column u) i := by
    simp only [Coeff.Y, column, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      mul_smul, smul_sub]
  have hz : c.Z (column (r • u)) = r • c.Z (column u) := by
    simp only [Coeff.Z, hy, map_smul, ← Finset.smul_sum, smul_add]
    simp only [column, Prod.smul_snd, Prod.smul_fst, map_smul]
  have hB (i : ι) : Corrected.B c (column (r • u)) i = r • Corrected.B c (column u) i := by
    simp only [Corrected.B_eq, column, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      mul_smul, smul_sub]
  have hx : Xa c (column (r • u)) = r • Xa c (column u) := by
    simp only [Xa, column, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      mul_smul, ← Finset.smul_sum, smul_add, smul_comm c.J r]
  have ha : Gₐ c (column (r • u)) = r • Gₐ c (column u) := by
    rw [Gₐ, Gₐ, hx]
    simp only [Flux.geometric, column, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_smul,
      smul_sub, smul_comm c.J r]
  have hi (i : ι) : Gᵢ c (column (r • u)) i = r • Gᵢ c (column u) i := by
    rw [Gᵢ, Gᵢ, hy]
    simp only [Flux.geometric, column, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply,
      smul_eq_mul, mul_smul, smul_sub, smul_comm c.J r]
  have hm (F : Form E) (v : E) : F (r • v) (r • v) = r ^ 2 * F v v := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  have hg (v w : E) : GeoFlux.component c A (r • v) (r • w) .a =
      r ^ 2 * GeoFlux.component c A v w .a := by
    simp only [GeoFlux.component, hm]
    ring
  simp only [collarPair, GeoFlux.flux, hz, hB, ha, hi, hx, hy, hg, hm, mul_add, Finset.mul_sum]

variable [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → Form E}
  {K : Set (Q ι E)} {M H j : ℝ}

/-- The empty word on the product chart (z,u) with graph z and
reference z − u realizes exactly the prescribed increment u. -/
theorem collarPair_smooth {w : Q ι E × Q ι E} (hb : b.RegularAt w.1)
    (hS : ContDiffAt ℝ 1 S w.1) (hj : w.1.2.1.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun p : Q ι E × Q ι E => collarPair (b.coeff p.1) (S p.1) p.2) w := by
  let e := fun _ : Unit => (0 : Q ι E × Q ι E)
  let q := fun p : Q ι E × Q ι E => p.1
  let r := fun p : Q ι E × Q ι E => p.1 - p.2
  have hq : ContDiff ℝ ∞ q := contDiff_fst
  have hr : ContDiff ℝ ∞ r := contDiff_fst.sub contDiff_snd
  have he : (fun p => chartFlux e q r b S [] .a p + chartGeoFlux e q r b S [] .a p) =
      fun p : Q ι E × Q ι E => collarPair (b.coeff p.1) (S p.1) p.2 := by
    funext p
    change collarPair (b.coeff p.1) (S p.1) (p.1 - (p.1 - p.2)) = _
    rw [sub_sub_cancel]
  rw [← he]
  exact (chartFlux_smooth (x := w) e [] .a hq hr hb hS hj).add
    (chartGeoFlux_smooth (x := w) e [] .a hq hr hb hS)

variable [FiniteDimensional ℝ E]

theorem UniformTest.collar_pair (h : UniformTest b S K M H) (hK : IsCompact K)
    (hS : ∀ z ∈ K, ContDiffAt ℝ 1 S z) (hj : 0 < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, j ≤ z.2.1.1 → ∀ u : Q ι E,
      |collarPair (b.coeff z) (S z) u| ≤ C * ‖u‖ ^ 2 := by
  let T := K ∩ {z : Q ι E | j ≤ z.2.1.1}
  have ht : IsCompact T := hK.inter_right
    (isClosed_le continuous_const (continuous_snd.fst.fst))
  let F := fun p : Q ι E × Q ι E => collarPair (b.coeff p.1) (S p.1) p.2
  have hc : ContinuousOn F (T ×ˢ Metric.closedBall (0 : Q ι E) 1) := by
    intro p hp
    have hz := hp.1.1
    exact (collarPair_smooth (w := p) (h.regular p.1 hz) (hS p.1 hz)
      (hj.trans_le hp.1.2).ne').continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (ht.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro z hz hJ u
  refine quadratic_ball_bound _ (collarPair_smul (b.coeff z) (S z)) ?_ u
  intro v hv
  rw [← Real.norm_eq_abs]
  exact (hC (z,v) ⟨⟨hz,hJ⟩,hv⟩).trans (le_max_right _ _)

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem UniformTest.collar_flux (h : UniformTest b S K M H) (hK : IsCompact K)
    (hS : ∀ z ∈ K, ContDiffAt ℝ 1 S z) (hj : 0 < j) (e : κ → D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : D → Q ι E) (φ ψ : D → ℝ) (α : List κ) (x : D),
      q x ∈ K → j ≤ (q x).2.1.1 →
      |chartFlux e q r b S α .a x + chartGeoFlux e q r b S α .a x| ≤
        C * (base (mixed e α (q-r) x) (mixed e α (φ-ψ) x) + state (mixed e α (q-r) x)) := by
  obtain ⟨C, hC, hc⟩ := h.collar_pair hK hS hj
  refine ⟨C, hC, ?_⟩
  intro q r φ ψ α x hz hJ
  let w := mixed e α (q-r) x
  let p := mixed e α (φ-ψ) x
  refine (hc (q x) hz hJ w).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have he : ‖w‖ = ‖((w.1,w.2.1),w.2.2)‖ := by simp only [Prod.norm_def, max_assoc]
  rw [he]
  exact (pair_sq _).trans (add_le_add (basic_sq w p) (state_sq w))

end
end Cusp.StripNorm
