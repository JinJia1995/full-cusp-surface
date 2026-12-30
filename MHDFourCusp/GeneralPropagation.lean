import MHDFourCusp.GeneralJetVelocity
import MHDFourCusp.GeneralTiming

/-!
# Propagation of both label derivatives through the long interval

Integrate the cubic spacing-rate error on the same ray, starting at
the genuine separation event. The missing lower-limit term in the
quadratic correction has size τ ε² times the jet of Q.
-/

set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Triple
open PlaneRays (Profile Background X α event Entrance)
open PlaneFlow (Below)
open PlaneEquations (Point pulled amplitude)
open Interaction (spacing)
open Mixed (time)
open scoped ContDiff

theorem spacing_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y c p b q : E} {ε τ t M A D : ℝ} (ht : 0 ≤ τ) (hq : ‖q‖ ≤ M)
    (h₀ : ‖y - c - ε • (τ • p + b)‖ ≤ A*ε^2)
    (h₁ : ‖x - y - (t-τ) • (ε • p + ε^2 • q)‖ ≤ D*ε^2) :
    ‖x - (c + (ε*t) • p + ε • b + (ε^2*t) • q)‖ ≤ (D+A+τ*M)*ε^2 := by
  have h₂ : ‖(ε^2*τ) • q‖ ≤ ε^2*τ*M := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ε^2*τ)]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  have he : x - (c + (ε*t) • p + ε • b + (ε^2*t) • q) =
      (x - y - (t-τ) • (ε • p + ε^2 • q)) +
      (y - c - ε • (τ • p + b)) - (ε^2*τ) • q := by module
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₀)) h₂).trans_eq (by ring))

theorem trace_inlet {b : ℝ} {φ : ℝ → State} (hb : b ∈ fields) (h : PlaneProfile φ)
    (i : Family) (a τ : ℝ) :
    Triple.trace (fun y => τ * compression (background b) φ i y + B b φ i y) a =
      τ • Triple.trace (compression (background b) φ i) a + Triple.trace (B b φ i) a := by
  have hh : ContDiffAt ℝ ∞ (compression (background b) φ i) a :=
    contDiffAt_const.mul (contDiff_infty_iff_deriv.mp (projection_smooth h b i)).2.contDiffAt
  have hm : ContDiffAt ℝ ∞ (fun y => τ • compression (background b) φ i y) a :=
    contDiffAt_const.smul hh
  exact (Triple.trace_add hm (B_smooth hb h i).contDiffAt).trans
    (congrArg (fun u => u + Triple.trace (B b φ i) a) (Triple.trace_smul τ hh))

def spacingJet (b : ℝ) (φ : ℝ → State) (i : Family) (ε t a : ℝ) : Triple ℝ :=
  constant (1:ℝ) + (ε*t) • Triple.trace (compression (background b) φ i) a +
    ε • Triple.trace (B b φ i) a + (ε^2*t) • Triple.trace (Q b φ i) a

theorem propagate_spacing {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R A τ δ L : ℝ} {K : Set State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0)
    (hk : IsCompact K) (hv : Convex ℝ K) (hz : K ⊆ zone)
    (hK : ∀ p, background (b p) ∈ K)
    (e : Entrance K τ A δ) (ha : R * Entry.radius δ 3 < A)
    (hA : R ≤ A) (ht : 4*A < τ) (hl : 0 ≤ L) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Background T U (b p) K → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε → ∀ i, |α U i z| ≤ A →
        let a := α U i z
        let J := spacing (X U i)
        ‖lift (0,1) J (z.1,a) - spacingJet (b p) (φ p) i ε z.1 a‖ ≤ E*ε^2 ∧
        ‖lift (0,1) (time J) (z.1,a) -
          (ε • Triple.trace (compression (background (b p)) (φ p) i) a +
            ε^2 • Triple.trace (Q (b p) (φ p) i) a)‖ ≤ E*ε^3 := by
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  obtain ⟨B,hB,inlet⟩ := entrance_jets hb hc h hf hr hs hk hv ho hK hA ht
  obtain ⟨C,hC,rate⟩ := compression_rate hb hc h hf hr hs hk hv hz hK e ha hA ht hl
  obtain ⟨M,hM,ref⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (reference_cost hb hc h hf hs A)).exists
  refine ⟨max C (C*L+B+τ*M),hC.trans (le_max_left _ _),?_⟩
  filter_upwards [inlet,rate,self_mem_nhdsWithin] with ε init r he
  have he' : 0 < ε := he
  intro p T U bg hp h₀ z hbelow hτ hL i hi
  let a := α U i z
  let J := spacing (X U i)
  let g := ε • Triple.trace (compression (background (b p)) (φ p) i) a +
    ε^2 • Triple.trace (Q (b p) (φ p) i) a
  have hy : τ ∈ Icc 0 z.1 := ⟨e.time_pos.le,hτ⟩
  have hw := bg.event_below i hbelow hy
  have hw' := bg.own_label i hbelow hy
  have hh := init p T U bg hp h₀ _ hw rfl i (by rwa [hw'])
  rw [hw'] at hh
  have hj := hh.2.1
  rw [trace_inlet (hb p) (h p)] at hj
  have hd (s) (hs : s ∈ Icc τ z.1) : ‖lift (0,1) (dir (1,0) J) (s,a) - g‖ ≤ C*ε^3 := by
    unfold g
    rw [← sub_sub]
    exact r p T U bg hp h₀ z hbelow hτ hL i hi s hs
  have sm (s) (hs : s ∈ Icc τ z.1) := (smooth_ray bg hbelow i
    (Icc_subset_Icc_left e.time_pos.le hs)).mono fun _ h => h.2.1
  have hi' := Triple.long_bound hτ hL he' hC sm hd
  have hb' := spacing_chain e.time_pos.le (ref i p _ hi).2.2.2.2.2 hj hi'
  exact ⟨hb'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
    (hd _ (right_mem_Icc.mpr hτ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg he'.le _))⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.propagate_spacing
