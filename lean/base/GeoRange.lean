import FirstRange
import GeoFlux
import CostSum

/-!
# Uniform geometric coefficients on the state chart

The spacing column contains the sum of the slope derivatives Rᵢ.
We bound that sum and its first variations on the same compact set
as the other coefficients. The resulting bound applies at every point
with 0 ≤ J ≤ 1, including points with zero spacing.
-/
namespace Cusp.StripNorm
open Frame Chain
open scoped ContDiff

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {b : Normal.Symbols ι E} {K : Set (Q ι E)} {B P : ℝ}

structure GeoRange (b : Normal.Symbols ι E) (K : Set (Q ι E)) (B P : ℝ) : Prop where
  first : FirstRange b K B P
  slopes : ∀ z ∈ K, (∑ i, ‖(b.coeff z).Ri i‖) ≤ P
  changes : ∀ z ∈ K, (∑ i, ‖fderiv ℝ (fun u => (b.coeff u).Ri i) z‖ * B) ≤ P

theorem geoRange_exists (hk : IsCompact K) (hb : ∀ z ∈ K, b.RegularAt z)
    (B : ℝ) : ∃ P : ℝ, 0 ≤ P ∧ GeoRange b K B P := by
  obtain ⟨L,hL⟩ := FirstRange.array hk B (fun i z => (b.coeff z).Ri i)
    (fun i z hz => (hb z hz).smooth.Ri i)
  obtain ⟨P,hP,hf⟩ := firstRange_exists hk hb B (∑ _i : ι, L)
  exact ⟨P, zero_le_one.trans hf.one, hf,
    fun z hz => (Finset.sum_le_sum (fun i _ => (hL i z hz).1)).trans hP,
    fun z hz => (Finset.sum_le_sum (fun i _ => (hL i z hz).2)).trans hP⟩

variable {D κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {q : D → Q ι E} {x : D}

theorem GeoRange.at_graph (g : GeoRange b K B P) (hq : ContDiff ℝ ∞ q)
    (hk : q x ∈ K) (hd : ∀ i, ‖directional e i q x‖ ≤ B)
    (t a : κ) (y : ι → κ) (hj : 0 ≤ (q x).2.1.1) (h1 : (q x).2.1.1 ≤ 1) :
    GeoBounds.Bounds (b.coeff (q x)) (lineVariation e t a y b q x) P := by
  have h := g.first.at_graph hq hk hd t a y
  refine ⟨hj, h1.trans g.first.one, h.polar, h.slope, g.slopes _ hk, h.dJ,
    h.dR, h.dV, ?_, g.first.one⟩
  intro ν
  refine le_trans (Finset.sum_le_sum ?_) (g.changes _ hk)
  intro i _
  exact FirstRange.along hq hd (direction t a y ν)
    ((g.first.regular _ hk).smooth.Ri i) le_rfl

end Cusp.StripNorm

namespace Cusp.GeometryCost
open Frame Column Geometric GeoBounds

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : Ω → ℝ} {c : Ω → Coeff ι E} {δ : Ω → Dir ι → Variation ι E}
  {f : Ω → Forms ι E} {K B C μ : ℝ}

/-- Pass from the signed terms in the geometric flux identity to the sum
of their absolute values before using the pointwise energy estimate. -/
theorem coefficients_le (A : Forms ι E) (c : Coeff ι E) (d : Dir ι → Variation ι E)
    (u : Q ι E) :
    |GeoFlux.coefficients A c d (StripNorm.column u)| ≤ total A c d u := by
  unfold GeoFlux.coefficients total
  exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))

theorem Setup.coefficients (h : Setup J c δ f K B C)
    (hμ : 0 < μ) (h1 : μ ≤ 1) (hm : ∀ z, μ ≤ J z) (z : Ω)
    (N n : ℕ) (u : Q ι E) (p : ℝ) :
    |GeoFlux.coefficients (f z) (c z) (δ z) (StripNorm.column u)| ≤
      multiplier ι K B C * μ ^ (-(1:ℝ)/2) * StripNorm.density N n (J z) u p := by
  have hp := pointwise h hμ h1 hm z u
  rw [abs_of_nonneg (total_nonneg _ _ _ _)] at hp
  have hcost := mul_nonneg (multiplier_nonneg ι h.hK h.hB h.hC)
    (Real.rpow_pos_of_pos hμ (-1/2)).le
  exact (coefficients_le _ _ _ u).trans (hp.trans (mul_le_mul_of_nonneg_left
    (density_le (hμ.le.trans (hm z)) N n u p) hcost))

end Cusp.GeometryCost
