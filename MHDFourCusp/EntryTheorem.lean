import MHDFourCusp.EntryGain
import MHDFourCusp.BootstrapRegion

/-!
# From the shared compact initial datum to the regional estimates

Given an arbitrary regular plane subgraph, the initial data alone
supply the entrance bounds. The estimates are uniform over such
subgraphs. In particular they require no family of solutions indexed
smoothly by the amplitude. The graph can be shorter than the entrance
time at some spatial positions.
-/

set_option autoImplicit false
namespace MHDFourCusp.Entry
open Filter Set Topology Wall MHD
open PlaneFlow (Below)
open PlaneRays (Background Entrance α X)
open scoped ContDiff
noncomputable section

variable {T : ℝ → ℝ} {K : Set State} {U : Wall.Field State}
  {b τ M C G ε δ A : ℝ} {N n : ℕ}

def slope (i : Family) := deriv (projected i)

def constant (M C G τ : ℝ) (p : ℕ) :=
  max M (max (StrongEstimate.total G*(2*M)*τ + M)
    (max (4*C*M*τ) (max ((4*C*M*τ)*(2*M) + C*(2*M)^2*τ + M)
      (max (cost M C τ p) (C*cost M C τ p)))))

theorem Window.entry (h : Window T K U b N τ M C ε) (co : StrongEstimate.Coeff K G)
    (e : Entrance K τ A δ) (hn : 1 ≤ n) (ha : radius δ n < A) :
    Bootstrap.Entry T U slope N n τ (constant M C G τ n) A ε := by
  let I := constant M C G τ n
  have bounds : M ≤ I ∧ (StrongEstimate.total G*(2*M)*τ + M) ≤ I ∧
      4*C*M*τ ≤ I ∧ ((4*C*M*τ)*(2*M) + C*(2*M)^2*τ + M) ≤ I ∧
      cost M C τ n ≤ I ∧ C*cost M C τ n ≤ I := by
    have hb : constant M C G τ n ≤ I := le_rfl
    unfold constant at hb
    simpa only [max_le_iff] using hb
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := bounds
  have he := h.pos.le
  constructor
  · intro z hz ht
    exact (h.state co hz ht.le).trans (mul_le_mul_of_nonneg_right b₂ he)
  · intro z hz ht ext j m hm
    exact (h.exterior e.gap e.pos hn hz ht.le (ha.trans_le (ext j)) m hm).trans
      (mul_le_mul_of_nonneg_right b₅ (pow_nonneg he _))
  · intro z hz ht i _
    exact (h.spacing hz ht.le i).trans (mul_le_mul_of_nonneg_right b₃ he)
  · intro z hz ht i _
    exact (h.amplitude hz ht.le i).trans (mul_le_mul_of_nonneg_right b₄ (sq_nonneg _))
  · intro i a _
    exact (h.init.profile i a).trans b₁
  · intro z hz ht i hi j hj m hm
    have est := h.incoming e hn ha hz ht hi hj m hm
    rw [← mul_assoc] at est
    exact est.trans (mul_le_mul_of_nonneg_right b₆ (pow_nonneg he _))

theorem small_window (hi : Initial N M) (hc : Costs K N C) (ht : 0 < τ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U b, Background T U b K → Datum T U ε →
      Window T K U b N τ M C ε := by
  have hu : ∀ᶠ ε in 𝓝 (0:ℝ), 2*M*ε < 1 :=
    ((continuous_const.mul continuous_id).continuousAt).eventually_lt
      continuousAt_const (by simp)
  have hv : ∀ᶠ ε in 𝓝 (0:ℝ), C*(2*M)^2*τ*ε < M :=
    ((continuous_const.mul continuous_id).continuousAt).eventually_lt
      continuousAt_const (by simpa using hi.pos)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hu,
    eventually_nhdsWithin_of_eventually_nhds hv,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε he hu' hv' he' T U b bg d
  exact ⟨bg,d,hi,hc,ht,he,le_of_lt he',hu'.le,hv'⟩

/-- Entrance estimates with constants fixed before choosing the solution,
the amplitude or the upper graph. -/
theorem from_data (N : ℕ) (hn : 1 ≤ n) (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : radius δ n < A) :
    ∃ I > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U b, Background T U b K → Datum T U ε →
      Bootstrap.Entry T U slope N n τ I A ε := by
  obtain ⟨M,hi⟩ := initial N
  obtain ⟨C,hC⟩ := costs N hc ho
  obtain ⟨G,hG⟩ := StrongEstimate.compact_coeff hc ho
  refine ⟨constant M C G τ n,hi.pos.trans_le (le_max_left _ _),?_⟩
  filter_upwards [small_window hi hC e.time_pos] with ε hw T U b bg d
  exact (hw T U b bg d).entry hG e hn ha

/-- Complete a priori estimate on each regular subgraph with the prescribed
initial values. Only the portion beyond the entrance time is measured here. -/
theorem regional_from_data (N : ℕ) (hn : 2 ≤ n) (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : radius δ n < A) {L : ℝ} (hl : 0 ≤ L) :
    ∃ R G I B H C : ℝ, 0 < R ∧ Metric.closedBall rest R ⊆ oblique ∧
      StrongEstimate.Coeff (Metric.closedBall rest R) G ∧ 0 < I ∧
      StrongEstimate.baseline N I G L < B ∧ B ≤ H ∧ 0 ≤ C ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U b, Background T U b K → Datum T U ε →
        ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
          Bootstrap.Estimate U slope N n R G I B H C L A δ ε z := by
  obtain ⟨I,hi,ent⟩ := from_data N (le_trans (by decide) hn) hc ho e ha
  obtain ⟨R,G,hr,hs,hg,boot⟩ := Bootstrap.regional_bootstrap
  obtain ⟨B,hb⟩ := exists_gt (StrongEstimate.baseline N I G L)
  obtain ⟨H,C,ε₀,hh,hc',he,hest⟩ := boot N I L A δ hi.le hl e.width e.pos B hb
  refine ⟨R,G,I,B,H,C,hr,hs,hg,hi,hb,hh,hc',?_⟩
  filter_upwards [ent,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds he)] with ε entry he' hb' T U b bg d
  exact hest n ε b τ T K U slope hn he' hb' bg e (entry T U b bg d)

/-- One fixed rest neighborhood works at every differentiation order
and for every requested weak exponent. The aperture and entry time
are chosen before the small parameter. -/
theorem regular_graph :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ oblique ∧
      ∀ (N n : ℕ), 2 ≤ n → ∀ (A τ L : ℝ),
      (17:ℝ)^(n-2) < A → 4*A < τ → 0 ≤ L →
      ∃ R G I B H C : ℝ, 0 < R ∧ Metric.closedBall rest R ⊆ oblique ∧
        StrongEstimate.Coeff (Metric.closedBall rest R) G ∧ 0 < I ∧
        StrongEstimate.baseline N I G L < B ∧ B ≤ H ∧ 0 ≤ C ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (T : ℝ → ℝ) (U : Wall.Field State),
          PlaneFlow.Slope T → (∀ a, 0 < T a) → (∀ a, U (0,a) = MHD.data ε a) →
          (∀ z, Below T z → PlaneEquations.SolutionAt 1 U z) →
          (∀ z, Below T z → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U y) →
          (∀ z, Below T z → U z ∈ Metric.closedBall rest r) →
          ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
            Bootstrap.Estimate U slope N n R G I B H C L A (1/2) ε z := by
  obtain ⟨r,hr,ho,bound,gap⟩ := PlaneRays.rest_neighborhood
  refine ⟨r,hr,ho,?_⟩
  intro N n hn A τ L ha ht hl
  have ha' : radius (1/2) n < A := by norm_num [radius]; exact ha
  have e : Entrance (Metric.closedBall rest r) τ A (1/2) :=
    ⟨gap,lt_trans (by positivity) ha,by norm_num,by linarith⟩
  obtain ⟨R,G,I,B,H,C,hR,hsub,co,hI,hB,hH,hC,est⟩ :=
    regional_from_data N hn (isCompact_closedBall rest r) ho e ha' hl
  refine ⟨R,G,I,B,H,C,hR,hsub,co,hI,hB,hH,hC,?_⟩
  filter_upwards [est] with ε he T U hs hp hd hu smooth state
  exact he T U 1 ⟨hs,hu,smooth,state,fun i z hz => bound i _ (state z hz)⟩ ⟨hp,hd⟩

end
end MHDFourCusp.Entry

