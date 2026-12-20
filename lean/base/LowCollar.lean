import LowSpatial
import CollarFlux
import LowSpatialSmooth

/-!
# Uniform control of the lower order label flux

The multiplier ranges over a compact interval while the commuted graph
increment ranges over the unit ball. The lower order state flux and the
geometric flux are quadratic in that increment and extend through zero
spacing. Thus the bound uses no lower threshold for the spacing.
-/

namespace Cusp.StripNorm
open Frame Chain Column Geometric LocalEnergy
open scoped ContDiff
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def lowerCollarPair (c : Coeff ι E) (A : Form E) (h : ℝ) (u : Q ι E) : ℝ :=
  lowerPair c A u h .a + GeoFlux.flux c A (column u) .a

theorem lowerCollarPair_smul (c : Coeff ι E) (A : Form E) (h : ℝ) (u : Q ι E) (r : ℝ) :
    lowerCollarPair c A h (r • u) = r ^ 2 * lowerCollarPair c A h u := by
  have hy (i : ι) : c.Y (column (r • u)) i = r • c.Y (column u) i := by
    simp only [Coeff.Y, column, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      mul_smul, smul_sub]
  have hz : c.Z (column (r • u)) = r • c.Z (column u) := by
    simp only [Coeff.Z, hy, map_smul, ← Finset.smul_sum, smul_add]
    simp only [column, Prod.smul_snd, Prod.smul_fst, map_smul]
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
  have hm (F : Form E) (v w : E) : F (r • v) (r • w) = r ^ 2 * F v w := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  have hg (v w : E) : GeoFlux.component c A (r • v) (r • w) .a =
      r ^ 2 * GeoFlux.component c A v w .a := by
    simp only [GeoFlux.component, hm]
    ring
  have ht (v : E) : r • v - h • (r • c.M v) = r • (v - h • c.M v) := by
    rw [smul_sub, smul_comm h r]
  rw [lowerCollarPair, lowerCollarPair, mul_add]
  apply congrArg₂ (· + ·)
  · simp only [lowerPair, TransportFlux.square, hy, hz, map_smul c.M, ht, hm, ← Finset.mul_sum]
    ring
  · simp only [GeoFlux.flux, ha, hi, hx, hy, hg, mul_add, Finset.mul_sum]

variable [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → Form E}
  {K : Set (Q ι E)} {M H : ℝ}

theorem lowerCollarPair_smooth {w : Q ι E × Q ι E × ℝ} (hb : b.RegularAt w.1)
    (hs : ContDiffAt ℝ 1 S w.1) :
    ContDiffAt ℝ 1 (fun p : Q ι E × Q ι E × ℝ =>
      lowerCollarPair (b.coeff p.1) (S p.1) p.2.2 p.2.1) w := by
  let e := fun _ : Unit => (0 : Q ι E × Q ι E × ℝ)
  let q := fun p : Q ι E × Q ι E × ℝ => p.1
  let r := fun p : Q ι E × Q ι E × ℝ => p.1 - p.2.1
  let η := fun p : Q ι E × Q ι E × ℝ => p.2.2
  have hq : ContDiff ℝ ∞ q := contDiff_fst
  have hr : ContDiff ℝ ∞ r := contDiff_fst.sub contDiff_snd.fst
  have hη : ContDiffAt ℝ 1 η w := contDiffAt_id.snd.snd
  have he : (fun p => chartLower e q r b S η [] .a p + chartGeoFlux e q r b S [] .a p) =
      fun p : Q ι E × Q ι E × ℝ => lowerCollarPair (b.coeff p.1) (S p.1) p.2.2 p.2.1 := by
    funext p
    change lowerCollarPair (b.coeff p.1) (S p.1) p.2.2 (p.1 - (p.1 - p.2.1)) = _
    rw [sub_sub_cancel]
  rw [← he]
  exact (chartLower_smooth (x := w) e [] .a hq hr hb hs hη).add
    (chartGeoFlux_smooth (x := w) e [] .a hq hr hb hs)

variable [FiniteDimensional ℝ E]

theorem UniformTest.lower_collar_pair (h : UniformTest b S K M H) (hK : IsCompact K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z) (Q₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ m : ℝ, |m| ≤ Q₀ → ∀ u : Q ι E,
      |lowerCollarPair (b.coeff z) (S z) m u| ≤ C * ‖u‖ ^ 2 := by
  let F := fun p : Q ι E × Q ι E × ℝ => lowerCollarPair (b.coeff p.1) (S p.1) p.2.2 p.2.1
  have hc : ContinuousOn F (K ×ˢ (Metric.closedBall (0 : Q ι E) 1 ×ˢ Set.Icc (-Q₀) Q₀)) :=
    fun p hp => (lowerCollarPair_smooth (w := p) (h.regular _ hp.1)
      (hs _ hp.1)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod ((isCompact_closedBall _ _).prod isCompact_Icc)).exists_bound_of_continuousOn hc
  refine ⟨max 0 C, le_max_left _ _, fun z hz m hm u => ?_⟩
  refine quadratic_ball_bound _ (lowerCollarPair_smul (b.coeff z) (S z) m) ?_ u
  intro v hv
  rw [← Real.norm_eq_abs]
  exact (hC (z,v,m) ⟨hz,hv,abs_le.mp hm⟩).trans (le_max_right _ _)

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem UniformTest.lower_collar_flux (h : UniformTest b S K M H) (hK : IsCompact K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z) (Q₀ : ℝ) (e : κ → D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : D → Q ι E) (φ ψ η : D → ℝ) (α : List κ) (x : D),
      q x ∈ K → |η x| ≤ Q₀ →
      |chartLower e q r b S η α .a x + chartGeoFlux e q r b S α .a x| ≤
        C * (base (mixed e α (q-r) x) (mixed e α (φ-ψ) x) + state (mixed e α (q-r) x)) := by
  obtain ⟨C,hC,hb⟩ := h.lower_collar_pair hK hs Q₀
  refine ⟨C,hC,fun q r φ ψ η α x hz hη => ?_⟩
  let w := mixed e α (q-r) x
  let p := mixed e α (φ-ψ) x
  refine (hb (q x) hz (η x) hη w).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have he : ‖w‖ = ‖((w.1,w.2.1),w.2.2)‖ := by simp only [Prod.norm_def, max_assoc]
  rw [he]
  exact (pair_sq _).trans (add_le_add (basic_sq w p) (state_sq w))

end
end Cusp.StripNorm
