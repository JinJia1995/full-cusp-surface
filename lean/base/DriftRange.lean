import DriftBound
import FirstRange
import SpatialHits

/-!
# Bounds for the two transport velocities on the graph

Compactness controls the ordinary coefficients and their first derivatives.
The only term requiring a sharper estimate is the transverse derivative
of J. Its square root bound is supplied separately, with constant R.
-/

namespace Cusp.StripNorm
open Frame Chain Column TransportFlux
open scoped ContDiff

variable {ι E κ D : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {K : Set (Q ι E)}

theorem drift_range (e : κ → D) (t a : κ) (y : ι → κ)
    (hk : IsCompact K) (hb : ∀ z ∈ K, b.RegularAt z) (B R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (q r : D → Q ι E), ContDiff ℝ ∞ q → ∀ x, q x ∈ K →
      (∀ i, ‖directional e i q x‖ ≤ B) →
      (∀ i, |SpatialHits.Jhit e (y i) q x| ≤ R * Real.sqrt (b.coeff (q x)).J) →
      ∀ L' : ℝ, L ≤ L' →
        DriftBounds (b.coeff (q x)) (b.model (q x)) (lines e t a y b q r [] x) L' := by
  obtain ⟨v,hv⟩ := FirstRange.entry hk B (fun z => (b.model z).L (b.coeff z).V)
    (fun z hz => (hb z hz).smooth.L.clm_apply (hb z hz).smooth.V)
  obtain ⟨s,hs⟩ := FirstRange.entry hk B (fun z => (b.coeff z).σ)
    (fun z hz => (hb z hz).smooth.σ)
  obtain ⟨d,hd⟩ := FirstRange.array hk B (fun i z => (b.coeff z).d i)
    (fun i z hz => (hb z hz).smooth.d i)
  refine ⟨max 0 (max (max v R) (max s d)),le_max_left _ _,?_⟩
  intro q r hq x hx hq₁ hj L' hL
  obtain ⟨hvr,hsd⟩ := max_le_iff.mp (max_le_iff.mp hL).2
  obtain ⟨hv',hR⟩ := max_le_iff.mp hvr
  obtain ⟨hs',hd'⟩ := max_le_iff.mp hsd
  have g := (hb _ hx).smooth
  refine ⟨?_,?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hv _ hx).1.trans hv'
  · have h : dσ (lines e t a y b q r [] x) =
        directional e a ((fun z => (b.coeff z).σ) ∘ q) x :=
      (along_graph e a hq (g.σ.differentiableAt (by simp))).deriv
    rw [h, ← Real.norm_eq_abs]
    exact (FirstRange.along hq hq₁ a g.σ (hs _ hx).2).trans hs'
  · have h : dd (lines e t a y b q r [] x) i =
        directional e (y i) ((fun z => (b.coeff z).d i) ∘ q) x :=
      (along_graph e (y i) hq ((g.d i).differentiableAt (by simp))).deriv
    rw [h, ← Real.norm_eq_abs]
    exact (FirstRange.along hq hq₁ (y i) (g.d i) (hd i _ hx).2).trans hd'
  · rw [← Real.norm_eq_abs]
    exact (hd i _ hx).1.trans hd'
  · have h : dJ (lines e t a y b q r [] x) (.y i) = SpatialHits.Jhit e (y i) q x :=
      (along_graph e (y i) hq (g.J.differentiableAt (by simp))).deriv
    rw [h]
    exact (hj i).trans (mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _))

end Cusp.StripNorm
