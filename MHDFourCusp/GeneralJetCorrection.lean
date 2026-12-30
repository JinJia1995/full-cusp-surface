import MHDFourCusp.GeneralJetReference

/-!
# Cubic bound for the genuine part of the spacing rate

The two second-order contributions are obtained from differentiating
the physical coefficient and from the nonlinear amplitude respectively.
The statement applies to the actual scalar jets, without a division by J.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set
open Triple (constant linear product)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R E M ε : ℝ} {K : Set State}

theorem small_amplitude {w v d : Triple ℝ} (he : 0 < ε) (hs : ε ≤ 1)
    (hE : 0 ≤ E) (hv : ‖v‖ ≤ M) (hd : ‖d‖ ≤ M)
    (hw : ‖w-ε • v-ε^2 • d‖ ≤ E*ε^3) : ‖w‖ ≤ (2*M+E)*ε := by
  have hM := (norm_nonneg _).trans hv
  have h₂ : ε^2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right he.le hs
  have h₃ : ε^3 ≤ ε := (pow_le_pow_of_le_one he.le hs (by decide : 2 ≤ 3)).trans h₂
  have hb : ‖w-ε • v‖ ≤ ε*M + E*ε := by
    refine (norm_le_norm_add_norm_sub' _ (ε^2 • d)).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact add_le_add (mul_le_mul h₂ hd (norm_nonneg _) he.le)
      (hw.trans (mul_le_mul_of_nonneg_left h₃ hE))
  refine (norm_le_norm_add_norm_sub' _ (ε • v)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg he.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left hv he.le) hb).trans_eq (by ring)

theorem corrected_product (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, R < |x| → φ p x = 0)
    (hk : IsCompact K) (hv : Convex ℝ K) (ho : K ⊆ oblique)
    (hK : ∀ p, background (b p) ∈ K) (A : ℝ) (hE : 0 ≤ E) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p i a, |a| ≤ A →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ w : Triple State, w.1 ∈ K →
        ∀ v : Triple ℝ,
        ‖w - constant (background (b p)) - ε • columnJet (b p) (φ p) i a‖ ≤ E*ε^2 →
        ‖v - ε • Triple.trace (deriv (projection (b p) (φ p) i)) a -
          ε^2 • Triple.trace (V₂ (b p) (φ p) i) a‖ ≤ E*ε^3 →
        ‖product (Triple.map (genuine i) w) v -
          ε • Triple.trace (compression (background (b p)) (φ p) i) a -
          ε^2 • Triple.trace (Q (b p) (φ p) i) a‖ ≤ D*ε^3 := by
  obtain ⟨M,hM,ref⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (reference_cost hb hc h hf hs A)).exists
  have hg (i) (y) (hy : y ∈ oblique) : ContDiffAt ℝ ∞ (genuine i) y :=
    PlaneEquations.speedDerivative_smooth i i hy
  obtain ⟨C,hC,cost⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => jet_taylor hk hv ho (hg i) M hE)).exists
  let S := 2*M+E
  have hS : M ≤ S := by unfold S; linarith only [hM,hE]
  have hS' := hM.trans_le hS
  refine ⟨4*C*S + 4*S*E + 4*S*(S+E),by positivity,?_⟩
  intro p i a ha ε he he' w hw v hu hv'
  obtain ⟨hc₀,hc₁,hz,hr,hd,_⟩ := ref i p a ha
  have h₁ := cost i _ (hK p) w hw _ hz ε he he' hu
  have h₂ := small_amplitude he he' hE hr hd hv'
  have h₃ := Triple.product_expansion he he' (hc₀.trans hS)
    (hc₁.trans hS) (hd.trans hS) h₂ h₁ hv'
  rw [trace_compression (h p),trace_correction (h p) i a ((V₂_jets hb hc h hf hs i).1 p)] at h₃
  exact h₃

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.corrected_product
