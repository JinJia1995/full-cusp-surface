import MHDFourCusp.BootstrapOpen
import MHDFourCusp.PlaneRays

/-!
# Closing the bootstrap on a common plane subgraph

The four charts are the forward and inverse MHD characteristic maps
starting at time zero. The entry data are on a single later slice
after separation. For each target we construct its own collection of
rays. Only the parts strictly earlier in time enter the bootstrap.

The background set K supplies the speed bound and a separation margin.
The radius R is used in the quantitative bootstrap. These sets need
not coincide.
-/
set_option autoImplicit false

namespace MHDFourCusp.Bootstrap
open Set Filter Topology Wall MHD WeakEstimate StrongEstimate
open PlaneFlow (Below)
open PlaneRays (Background Entrance Matches tracks X α event speed)
open scoped ContDiff
noncomputable section

/-- Bounds only on the entry slice. The function hᵢ denotes
the derivative of the projected profile in the paper. -/
structure Entry (T : ℝ → ℝ) (U : Profile) (h : Family → ℝ → ℝ)
    (N p : ℕ) (τ I A ε : ℝ) : Prop where
  state : ∀ z, Below T z → z.1 = τ → ‖U z - rest‖ ≤ I*ε
  outside : ∀ z, Below T z → z.1 = τ → Exterior (α U) A z →
    ∀ j m, m ≤ N → |spatial mhd j m U z| ≤ I*ε^p
  spacing : ∀ z, Below T z → z.1 = τ → ∀ i, |α U i z| ≤ A →
    |J (X U) (α U) i z - 1| ≤ I*ε
  wave : ∀ z, Below T z → z.1 = τ → ∀ i, |α U i z| ≤ A →
    |amp U (X U) (α U) i z - ε*h i (α U i z)| ≤ I*ε^2
  profile : ∀ i a, |a| ≤ A → |h i a| ≤ I
  weak : ∀ z, Below T z → z.1 = τ → ∀ i, |α U i z| ≤ A →
    ∀ j, j ≠ i → ∀ m ≤ N, |W U (X U) (α U) i j m z| ≤ I*ε^p

/-- Quantitative improvements at each point, including both sides
of a wall. -/
structure Estimate (U : Profile) (h : Family → ℝ → ℝ) (N p : ℕ)
    (R G I B H C L A δ ε : ℝ) (z : Point) : Prop extends
    Strict U (X U) (α U) N p R A B ε z where
  stateBound : ‖U z - rest‖ ≤ stateCost G I B L A δ * ε
  exteriorBound : Exterior (α U) A z → ∀ j m, m ≤ N →
    |spatial mhd j m U z| ≤ lead N I * ε^p + C*ε^(p+1)
  amplitudeBound : ∀ i, |α U i z| ≤ A →
    |amp U (X U) (α U) i z - ε*h i (α U i z)| ≤ (I+H*L)*ε^2
  spacingBound : ∀ i, |α U i z| ≤ A →
    |J (X U) (α U) i z| ≤ Jlead G I L + Jerror G I B H L * ε
  positive : ∀ i, 0 < J (X U) (α U) i z
  weakBound : ∀ i, |α U i z| ≤ A → ∀ j, j ≠ i → ∀ m ≤ N,
    |W U (X U) (α U) i j m z| ≤ lead N I * ε^p + C*ε^(p+1)

variable {U : Profile} {T : ℝ → ℝ} {K : Set State} {h : Family → ℝ → ℝ}
variable {N p : ℕ} {R G I B H C L A δ ε b τ : ℝ}
variable {z : Point} {i j : Family} {P : Track} {t : ℝ}


theorem q_eq (m : Matches U τ A δ z P) (i : Family) (t : ℝ) :
    P.q i t = q (α U) i (P.z t) := by
  rw [Ray.q,m.label]
  rfl

theorem value_eq (m : Matches U τ A δ z P) (i : Family) (t : ℝ) (d : ℕ) :
    P.value mhd U d (some i) t = W U (X U) (α U) i P.j d (P.z t) := by
  simp only [Ray.value,q_eq m,m.chart,W]

theorem exterior_eq (m : Matches U τ A δ z P) (ht : t ∈ Icc P.a P.b) :
    t ∈ P.region none ↔ Exterior (α U) A (P.z t) := by
  constructor
  · intro ho i
    have h := P.exterior_all ho i
    rwa [m.label,m.width] at h
  · intro ho
    refine ⟨ht,fun i _ => ?_⟩
    rw [m.label,m.width]
    exact ho i

theorem strip_eq (m : Matches U τ A δ z P) (ht : t ∈ Icc P.a P.b) :
    t ∈ P.region (some i) ↔ i ≠ P.j ∧ |α U i (P.z t)| ≤ A := by
  simp only [Ray.region,mem_setOf_eq,ht,true_and,m.label,m.width]

structure Setup (T : ℝ → ℝ) (U : Profile) (b : ℝ) (K : Set State) (h : Family → ℝ → ℝ)
    (N p : ℕ) (τ R G I B H C L A δ ε : ℝ) : Prop where
  bg : Background T U b K
  entry : Entrance K τ A δ
  traces : Entry T U h N p τ I A ε
  improve : Improvement R G N p I B H C L A δ ε b U

def Earlier (U : Profile) (N p : ℕ) (τ R A B ε : ℝ) (z : Point) :=
  ∀ x ∈ past τ z, x.1 < z.1 → Strict U (X U) (α U) N p R A B ε x

namespace Setup

variable (s : Setup T U b K h N p τ R G I B H C L A δ ε)
include s

theorem smooth (hz : Below T z) : SmoothAt U (X U) (α U) z := by
  have hp := s.bg.physical z hz
  exact ⟨mhd_regular hp.plane hp.admissible (s.bg.smooth z hz)
    (hp.ambient.mono fun _ he => by rw [he,neg_add_cancel]),
    fun i => (s.bg.inverse i hz).1.continuousAt,
    fun i => ((s.bg.velocity i).travel hz).smooth,
    fun i => s.bg.event_end i hz⟩

theorem initial (m : Matches U τ A δ z P) (hz : Below T z) :
    ∀ k, P.a ∈ P.region k → ∀ d ≤ N, |P.value mhd U d k P.a| ≤ I*ε^p := by
  have ht := left_mem_Icc.mpr P.order
  have hu := m.below s.bg s.entry hz ht
  intro k hk d hd
  cases k with
  | none =>
    exact s.traces.outside _ hu m.start ((exterior_eq m ht).mp hk) _ _ hd
  | some i =>
    rw [value_eq m]
    exact s.traces.weak _ hu m.start _ ((strip_eq m ht).mp hk).2 _ hk.2.1.symm d hd


/-- Each incoming chart is tested only before the terminal time.
Membership in the closed ball at the endpoint follows by continuity,
including the case when the endpoint is the entry point. -/
theorem prior (m : Matches U τ A δ z P) (hz : Below T z)
    (hl : z.1-τ ≤ L/ε) (early : Earlier U N p τ R A B ε z) :
    RawPrior P U b (Metric.closedBall rest R) N p I B L A δ ε := by
  have hk (t) (ht : t ∈ Icc P.a P.b) (he : t < P.b) :
      Strict U (X U) (α U) N p R A B ε (P.z t) := by
    have hh : P.z t ∈ past τ z := by
      rw [m.path]
      exact ⟨s.bg.event_cone _ hz (m.time s.entry ht),m.start.ge.trans ht.1⟩
    exact early _ hh (he.trans_eq m.stop)
  have hi : U (P.z P.a) ∈ Metric.closedBall rest R := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (s.traces.state _ (m.below s.bg s.entry hz (left_mem_Icc.mpr P.order))
      m.start).trans s.improve.entry.le
  have f := m.flow s.bg s.entry hz
  have flow : Flow P U b (Metric.closedBall rest R) := {
    f with states := closed_states Metric.isClosed_closedBall f.physical f.ray hi (fun t ht => Metric.ball_subset_closedBall (hk t (Ico_subset_Icc_self ht) ht.2).state) }
  refine ⟨flow,by rw [m.start,m.stop]; exact hl,m.width,m.margin,s.initial m hz,?_,?_⟩
  · intro t ht he j d hd
    exact ((hk t ht.1 he).outside ((exterior_eq m ht.1).mp ht) j d hd).le
  · intro i t ht he
    rw [m.chart,q_eq m]
    exact ((hk t ht.1 he).inside i ((strip_eq m ht.1).mp ht).2).raw


/-- Along a principal ray its own inverse label is fixed. In particular
a ray on a wall uses that same wall all the way down to entry. -/
theorem principal (hz : Below T z) (ht : τ ≤ z.1)
    (hl : z.1-τ ≤ L/ε) (early : Earlier U N p τ R A B ε z) (hi : |α U i z| ≤ A) :
    Principal i U (X U i) (α U i z) τ z.1 (h i (α U i z)) b
      (Metric.closedBall rest R) N p I B L ε := by
  have sub : Icc τ z.1 ⊆ Icc 0 z.1 := Icc_subset_Icc_left s.entry.time_pos.le
  have hy (t) (h₁ : t ∈ Icc τ z.1) := s.bg.event_below i hz (sub h₁)
  have eq (t) (h₁ : t ∈ Icc τ z.1) :
      q (α U) i (event U i z t) = (t,α U i z) :=
    Prod.ext rfl (s.bg.own_label i hz (sub h₁))
  have past' (t) (h₁ : t ∈ Ico τ z.1) :
      Strict U (X U) (α U) N p R A B ε (event U i z t) :=
    early _ ⟨s.bg.event_cone i hz (sub (Ico_subset_Icc_self h₁)),h₁.1⟩ h₁.2
  have hu := left_mem_Icc.mpr ht
  have h₀ := hy τ hu
  have he := s.bg.own_label i hz (sub hu)
  have ha : |α U i (event U i z τ)| ≤ A := by rwa [he]
  refine ⟨ht,hl,fun t h₁ => s.bg.physical _ (hy t h₁),?_,
    fun t h₁ => (s.bg.smooth _ (hy t h₁)).self_of_nhds,?_,
    s.traces.state _ h₀ rfl,?_,?_,s.traces.profile _ _ hi,
    fun t h₁ => Metric.ball_subset_closedBall (past' t h₁).state,?_⟩
  · intro t h₁
    rw [← eq t h₁]
    exact s.bg.characteristic i (hy t h₁)
  · intro t h₁
    rw [← eq t h₁]
    exact (s.smooth (hy t h₁)).forward i
  · have hb := s.traces.spacing _ h₀ rfl i ha
    rwa [J,eq τ hu] at hb
  · have hb := s.traces.wave _ h₀ rfl i ha
    rwa [amp,eq τ hu,he] at hb
  · intro t h₁
    rw [← eq t (Ico_subset_Icc_self h₁)]
    exact ((past' t h₁).inside i (by
      rw [s.bg.own_label i hz (sub (Ico_subset_Icc_self h₁))]
      exact hi)).raw


/-- At a common endpoint obtain the two weak representations by
following the corresponding rays from that same entry slice. The
order induction in `Improvement.weak` uses only lower orders at this
endpoint, even if one of its two representations has just appeared. -/
theorem step (hz : Below T z) (ht : τ ≤ z.1) (hl : z.1-τ ≤ L/ε)
    (early : Earlier U N p τ R A B ε z) :
    Estimate U h N p R G I B H C L A δ ε z := by
  have hw := s.improve.weak _ (s.bg.covered s.entry hz ht)
    (fun _ m => s.prior m hz hl early)
  have he (ext : Exterior (α U) A z) (j : Family) (d : ℕ) (hd : d ≤ N) :
      |spatial mhd j d U z| ≤ lead N I * ε^p + C*ε^(p+1) ∧
      |spatial mhd j d U z| < B*ε^p := by
    obtain ⟨P,m,hj⟩ := s.bg.track s.entry hz ht (ext j)
    change Matches U τ A δ z P at m
    have ho := hw d hd P m none ((m.exterior s.bg hz).mpr ext)
    simpa only [Ray.value,hj,m.endpoint s.bg hz] using ho
  have hi (i : Family) (ha : |α U i z| ≤ A)
      (j : Family) (hj : j ≠ i) (d : ℕ) (hd : d ≤ N) :
      |W U (X U) (α U) i j d z| ≤ lead N I * ε^p + C*ε^(p+1) ∧
      |W U (X U) (α U) i j d z| < B*ε^p := by
    obtain ⟨P,m,heq,hend⟩ := s.bg.foreign s.entry hz ht ha hj
    change Matches U τ A δ z P at m
    have new := hw d hd P m (some i) hend
    rwa [value_eq m,m.endpoint s.bg hz,heq] at new
  have strong (i) (ha : |α U i z| ≤ A) :=
    s.improve.principal _ _ _ _ _ _ (s.principal hz ht hl early ha)
  have hs : ‖U z - rest‖ ≤ stateCost G I B L A δ * ε ∧ U z ∈ Metric.ball rest R := by
    by_cases ext : Exterior (α U) A z
    · obtain ⟨P,m,_⟩ := s.bg.track s.entry hz ht (ext .rightFast)
      change Matches U τ A δ z P at m
      have hb := s.improve.state P (s.prior m hz hl early)
        (s.traces.state _ (m.below s.bg s.entry hz (left_mem_Icc.mpr P.order)) m.start)
      rwa [m.endpoint s.bg hz] at hb
    · unfold Exterior at ext
      push_neg at ext
      obtain ⟨i,ha⟩ := ext
      have hb := (strong i ha.le).2.2.2.2
      change ‖U (event U i z z.1) - rest‖ ≤ _ ∧ U (event U i z z.1) ∈ _ at hb
      rwa [s.bg.event_end _ hz] at hb
  refine ⟨⟨hs.2,fun ext j d hd => (he ext j d hd).2,?_⟩,hs.1,
    fun ext j d hd => (he ext j d hd).1,fun i ha => (strong i ha).1,
    fun i ha => (strong i ha).2.2.1,?_,fun i ha j hj d hd => (hi i ha j hj d hd).1⟩
  · intro i ha
    have hsi := strong i ha
    exact ⟨hsi.2.2.2.1,hsi.2.1,fun j hj d hd => (hi i ha j hj d hd).2⟩
  · intro i
    change 0 < Interaction.spacing (X U i) (z.1,α U i z)
    rw [s.bg.jacobian i hz]
    exact Real.exp_pos _


/-- There can be no first failure in the truncated backward cone of z.
The top profile needs no horizontal extension beyond the cone. -/
theorem strict (hz : Below T z) (ht : τ ≤ z.1) (hl : z.1-τ ≤ L/ε) :
    Strict U (X U) (α U) N p R A B ε z := by
  have reg (y) (hy : y ∈ past τ z) : Below T y := hz.cone_subset s.bg.slope hy.1
  refine strict_induction s.entry.time_pos.le ht (fun y hy => s.smooth (reg y hy)) ?_
  intro y hy early
  exact (s.step (reg _ hy) hy.2 ((sub_le_sub_right hy.1.1.2 τ).trans hl) early).toStrict

theorem estimate (hz : Below T z) (ht : τ ≤ z.1) (hl : z.1-τ ≤ L/ε) :
    Estimate U h N p R G I B H C L A δ ε z := by
  refine s.step hz ht hl ?_
  intro y hy _
  exact s.strict (hz.cone_subset s.bg.slope hy.1) hy.2
    ((sub_le_sub_right hy.1.1.2 τ).trans hl)

end Setup

/-- An a priori estimate on every regular subgraph. There are no hypotheses
about earlier bootstrap bounds, partitions of rays, or terminal traces.
The radius and coefficients are uniform in the profile and the subgraph.
The entrance slice, the constant in its estimates and the graph length
are specified before selecting the amplitude threshold. -/
theorem regional_bootstrap :
    ∃ R G : ℝ, 0 < R ∧ Metric.closedBall rest R ⊆ oblique ∧
      StrongEstimate.Coeff (Metric.closedBall rest R) G ∧
      ∀ (N : ℕ) (I L A δ : ℝ), 0 ≤ I → 0 ≤ L → 0 < A → 0 < δ →
      ∀ B, baseline N I G L < B →
      ∃ H C ε₀ : ℝ, B ≤ H ∧ 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ (p : ℕ) (ε b τ : ℝ) (T : ℝ → ℝ) (K : Set State) (U : Profile)
          (h : Family → ℝ → ℝ),
        2 ≤ p → 0 < ε → ε < ε₀ → Background T U b K → Entrance K τ A δ →
        Entry T U h N p τ I A ε →
        ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
          Estimate U h N p R G I B H C L A δ ε z := by
  obtain ⟨R,G,hr,ho,hg,hN⟩ := joint_bootstrap
  refine ⟨R,G,hr,ho,hg,?_⟩
  intro N I L A δ hi hl ha hd B hb
  obtain ⟨H,C,ε₀,hh,hc,he,hx⟩ := hN N I L A δ hi hl ha hd B hb
  refine ⟨H,C,ε₀,hh,hc,he,?_⟩
  intro p ε b τ T K U h hp hε hes bg entry data z hz ht hl
  exact Setup.estimate ⟨bg,entry,data,hx _ _ _ _ hp hε hes⟩ hz ht hl

end
end MHDFourCusp.Bootstrap
