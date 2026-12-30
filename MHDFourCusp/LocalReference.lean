import MHDFourCusp.LocalPressure
import MHDFourCusp.PhysicalGradient

/-!
# An open set of Cartesian jets near each incoming pressure chart

The Cartesian gradient need not be bounded along an incoming sheet.
We multiply the spatial derivatives by the reference spacing, leaving
the state unchanged. In these variables the plane jet has a finite
limit and the signed pressure derivative equals one. Both the tilted
symbol and the shift Jσ are invariant under this rescaling.

Consequently one radius in the rescaled variables works up to the
contact time, on the regular side, and throughout the transverse torus.
No condition on the time derivative is imposed beyond the equation.
-/

set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.MHD.PressureRows
open Filter Topology
open Divergence (Point Field Scalar SolvesAt)
open scoped ContDiff

abbrev SpatialJet := State × State × Bundle

/-- The weight is the spacing of the reference, independent of the
perturbed field. -/
def weighted (m : ℝ) (q : CartesianJet) : SpatialJet :=
  (q.1,m • q.2 db,fun i => m • q.2 (dy i))

def readY (i : Axis) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj (some i.succ)

/-- The tests of LocalPressure use only the three spatial directions.
Their evaluation therefore allows the time component to be set to zero. -/
def complete (v : SpatialJet) : CartesianJet :=
  (v.1,label.smulRight v.2.1 + ∑ i, (readY i).smulRight (v.2.2 i))

theorem complete_continuous : Continuous complete := by
  have hs (p : Point →L[ℝ] ℝ) : Continuous (fun w : State => p.smulRight w) :=
    (ContinuousLinearMap.smulRightL ℝ Point State p).continuous
  refine continuous_fst.prodMk (((hs label).comp (continuous_fst.comp continuous_snd)).add ?_)
  exact continuous_finset_sum Finset.univ fun i =>
    fun _ => (hs (readY i)).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

theorem readY_b (i : Axis) : readY i db = 0 := by
  change Cusp.Cartesian.e (n := 2) (some 0) (some i.succ) = 0
  simp [Cusp.Cartesian.e]

theorem readY_y (i j : Axis) : readY i (dy j) = if i = j then 1 else 0 := by
  change Cusp.Cartesian.e (n := 2) (some j.succ) (some i.succ) = _
  simp [Cusp.Cartesian.e,Pi.single_apply]

theorem complete_b (v : SpatialJet) : (complete v).2 db = v.2.1 := by
  simp [complete,ContinuousLinearMap.sum_apply,readY_b]

theorem complete_y (v : SpatialJet) (i : Axis) : (complete v).2 (dy i) = v.2.2 i := by
  simp only [complete,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,label_y,readY_y,ite_smul,zero_smul,one_smul,
    zero_add,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def rescale (m : ℝ) (q : CartesianJet) := complete (weighted m q)

variable {m : ℝ} {q : CartesianJet} {ℓ : Row}

theorem rescale_x (m : ℝ) (q : CartesianJet) (ℓ : Row) :
    pressureX ℓ (rescale m q) = m * pressureX ℓ q := by
  rw [pressureX,rescale,complete_b,weighted,map_smul]
  rfl

theorem rescale_y (m : ℝ) (q : CartesianJet) (ℓ : Row) (i : Axis) :
    pressureY ℓ (rescale m q) i = m * pressureY ℓ q i := by
  rw [pressureY,rescale,complete_y,weighted,map_smul]
  rfl

theorem rescale_tilt (hm : m ≠ 0) (q : CartesianJet) (ℓ : Row) :
    tilt ℓ (rescale m q) = tilt ℓ q := by
  funext i
  rw [tilt,rescale_y,rescale_x,← mul_neg,mul_div_mul_left _ _ hm]
  rfl

theorem rescale_input (hm : m ≠ 0) (q : CartesianJet) (ℓ : Row) :
    input ℓ (rescale m q) = input ℓ q :=
  Prod.ext rfl (rescale_tilt hm q ℓ)

theorem rescale_data (hm : m ≠ 0) (q : CartesianJet) (e : Eigen) :
    atJet e (rescale m q) =
      let h := atJet e q
      (⟨h.U,m⁻¹*h.J,h.K,m • h.V,fun i => m • h.W i⟩ : Data) := by
  simp only [atJet,rescale_x,rescale_tilt hm,rescale_input hm,mul_inv,
    show (rescale m q).2 db = m • q.2 db from complete_b _,
    show ∀ i, (rescale m q).2 (dy i) = m • q.2 (dy i) from complete_y _,
    smul_add,smul_sub,mul_smul,smul_comm _ m]
  rfl

theorem rescale_shift (hm : m ≠ 0) (q : CartesianJet) (e : Eigen) :
    shift e (rescale m q) = shift e q := by
  rw [shift,rescale_data hm]
  let h := atJet e q
  let k : Data := ⟨h.U,m⁻¹*h.J,h.K,m • h.V,fun i => m • h.W i⟩
  have hg : (e.frame k).G = m • (e.frame h).G := by
    change (e.frame h).M (m • h.V) + (e.frame h).div (fun i => m • h.W i) = _
    simp only [Frame.G,Frame.div,map_smul,smul_add,Finset.smul_sum]
    rfl
  change m⁻¹*h.J * (e.frame k).σ = h.J * (e.frame h).σ
  rw [Frame.σ,hg,map_smul,smul_eq_mul,← mul_neg]
  change m⁻¹*h.J * (m * (e.frame h).σ) = _
  rw [mul_assoc,mul_left_comm h.J,inv_mul_cancel_left₀ hm]

namespace Selection
variable {i : Family} {a : State} {d : ℝ} (s : Selection i a d)

/-- The limiting spatial jet of a pressure-normalized plane wave. -/
def axisJet : SpatialJet := (a,s.e.vector (a,0),0)

theorem axis_pressure : pressureX s.e.ℓ (complete s.axisJet) = 1 := by
  rw [pressureX,complete_b]
  exact s.branch.smooth.self_of_nhds.2.2.1.unit.self_of_nhds

theorem axis_y : pressureY s.e.ℓ (complete s.axisJet) = 0 := by
  funext i
  rw [pressureY,complete_y]
  exact map_zero _

theorem axis_data : atJet s.e (complete s.axisJet) = ⟨a,1,0,0,0⟩ := by
  have ht : tilt s.e.ℓ (complete s.axisJet) = 0 := by
    funext i
    simp only [tilt,s.axis_y,Pi.zero_apply,neg_zero,zero_div]
  have ha : input s.e.ℓ (complete s.axisJet) = (a,0) := Prod.ext rfl ht
  rw [atJet,s.axis_pressure,ht,ha,inv_one,complete_b]
  simp only [complete_y,axisJet,Pi.zero_apply,zero_smul,one_smul,sub_self,add_zero]
  rfl

theorem axis_accepted : complete s.axisJet ∈ s.accepted := by
  have hpos : 0 < pressureX s.e.ℓ (complete s.axisJet) := zero_lt_one.trans_eq s.axis_pressure.symm
  refine ⟨plane_mem (q := complete s.axisJet) (ℓ := s.e.ℓ) s.radius hpos s.axis_y,?_⟩
  rw [shift,s.axis_data]
  simpa [Frame.σ,Frame.G,Frame.div,Eigen.frame] using half_pos s.positive

theorem of_rescale (hm : 0 < m) (hq : rescale m q ∈ s.accepted) : q ∈ s.accepted := by
  have hi := (admissible_iff s.radius).mp hq.1
  rw [rescale_x,rescale_input hm.ne'] at hi
  refine ⟨(admissible_iff s.radius).mpr ⟨pos_of_mul_pos_right hi.1 hm.le,hi.2⟩,?_⟩
  rw [← rescale_shift hm.ne']
  exact hq.2

/-- Uniformity in m follows from invariance of the two tests and
openness at a single finite jet. -/
theorem tolerance :
    ∃ ρ > (0:ℝ), ∀ {m : ℝ} {q : CartesianJet}, 0 < m →
      dist (weighted m q) s.axisJet < ρ → q ∈ s.accepted ∧
        1/2 < m * pressureX s.e.ℓ q ∧ m * pressureX s.e.ℓ q < 3/2 := by
  have h₀ : pressureX s.e.ℓ (complete s.axisJet) ∈ Set.Ioo (1/2 : ℝ) (3/2) := by
    rw [s.axis_pressure]
    constructor <;> norm_num
  have ha : ∀ᶠ v in 𝓝 s.axisJet, complete v ∈ s.accepted :=
    complete_continuous.continuousAt.eventually (s.opened.mem_nhds s.axis_accepted)
  have hp : ∀ᶠ v in 𝓝 s.axisJet, pressureX s.e.ℓ (complete v) ∈ Set.Ioo (1/2 : ℝ) (3/2) :=
    ((pressureX_continuous _).comp complete_continuous).continuousAt.eventually
      (isOpen_Ioo.mem_nhds h₀)
  obtain ⟨ρ,hρ,hb⟩ := Metric.eventually_nhds_iff.mp (ha.and hp)
  refine ⟨ρ,hρ,?_⟩
  intro m q hm hq
  obtain ⟨hk,hl⟩ := hb hq
  rw [← rescale_x]
  exact ⟨s.of_rescale hm hk,hl⟩

/-- The inverse spacing of the new graph is controlled in the units
of the reference spacing at the physical anchor. -/
theorem weighted_patch :
    ∃ ρ > (0:ℝ), ∀ {m : ℝ} {u : Field} {x : Point}, 0 < m →
      dist (weighted m (jetAt u x)) s.axisJet < ρ →
      ContDiffAt ℝ 2 u x → (∀ᶠ p in 𝓝 x, SolvesAt u p) → ∀ c : ℝ,
      ∃ Φ : Scalar, Chart.WithGap ⟨u,Φ,s.e⟩ c x s.δ ∧
        m/2 < D db Φ (forward u s.e.ℓ c x) ∧ D db Φ (forward u s.e.ℓ c x) < 2*m := by
  obtain ⟨ρ,hρ,hs⟩ := s.tolerance
  refine ⟨ρ,hρ,?_⟩
  intro m u x hm hq hu hg c
  obtain ⟨ha,h₁,h₂⟩ := hs hm hq
  have hp := ha.1.1
  obtain ⟨Φ,hΦ⟩ := s.section_exists c hu hg ha
  refine ⟨Φ,hΦ,?_⟩
  have hj : D db Φ (forward u s.e.ℓ c x) = (pressureX s.e.ℓ (jetAt u x))⁻¹ :=
    hΦ.spacing (hu.differentiableAt (by decide)) hp.ne'
  rw [hj,← one_div,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [h₁,h₂]

end Selection
end MHDFourCusp.MHD.PressureRows

namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection SpatialJet)
open scoped ContDiff

variable {ε η B r R l t b x₀ m : ℝ} {C τ a x : Family → ℝ}
  {T : ℝ → ℝ} {U : Field} {i : Family} {q : Point}
  {d : Development (planeProblem ε)}

namespace Window
variable (w : Window i U l t b x₀ m R)

/-- The pressure-normalized reference jet, defined up to the contact. -/
def spatial (q : Point) : SpatialJet := (w.Z q,w.N q,0)

def base (q : Point) (y : Y 2) := event q.1 (w.Φ q) y

/-- Choose the level origin to reproduce the pressure label of the plane
chart on its regular part. -/
def origin : ℝ := row m (w.ch.state (t,b))

theorem spatial_smooth : ContDiffOn ℝ ∞ w.spatial (outgoing (Ioc l t) R) :=
  w.smooth_Z.prodMk (w.N_smooth.prodMk contDiffOn_const)

theorem spatial_limit (s : Selection i (w.ch.state (t,b)) m) :
    w.spatial (t,0) = s.axisJet := by
  have hf := (s.flat _ (show dist (w.ch.state (t,b)) (w.ch.state (t,b)) < s.r by
    rw [dist_self]; exact s.radius)).2
  rw [spatial,w.N_eq w.center,w.at_contact.2,w.critical.1,zero_smul,add_zero,← hf]
  rfl

/-- The comparison first takes place inside the actual incoming strip.
The resulting neighborhood uses the ordinary distance in time and label. -/
theorem near_contact (s : Selection i (w.ch.state (t,b)) m) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > (0:ℝ), ∀ q : Point, dist q (t,0) < r → q.1 < t →
      q ∈ outgoing (Ioc l t) R ∧ dist (w.spatial q) s.axisJet < ρ := by
  have hh := (w.spatial_smooth.continuousOn _ w.center).tendsto
  rw [w.spatial_limit s] at hh
  have hb : ∀ᶠ q in 𝓝 (t,(0:ℝ)), q ∈ outgoing (Ioc l t) R →
      dist (w.spatial q) s.axisJet < ρ :=
    eventually_nhdsWithin_iff.mp (hh.eventually (Metric.ball_mem_nhds _ hρ))
  have hi : ∀ᶠ q : Point in 𝓝 (t,0), l < q.1 ∧ q.2 ∈ Ioo (-(R/4)) (R/4) :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds w.ch.start)).and
      (continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds w.center.2))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (hi.and hb)
  refine ⟨δ,hδ,?_⟩
  intro q hq ht
  obtain ⟨⟨hl,hy⟩,hs⟩ := h hq
  have he : q ∈ outgoing (Ioc l t) R := ⟨⟨hl,ht.le⟩,hy⟩
  exact ⟨he,hs he⟩

end Window

namespace Reference

variable (h : Ready ε η B r C T U τ a x)
  (hd : PlaneConclusion ε η B r C T U τ a x d) (w : Reference ε η R U τ a x i)
  (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (ht : q.1 < τ i)
include h hd hq ht

theorem weighted_eq (y : Y 2) :
    weighted (w.J q) (jetAt d.sol (w.base q y)) = w.spatial q := by
  obtain ⟨hx,hu⟩ := incoming_physical h hd w hq ht y
  have hp : 0 < time 2 (w.base q y) := by
    rw [Window.base,time_event]
    exact (show (0:ℝ) < 73 by norm_num).trans_le ((h.formation.late i).trans hq.1.1.le)
  refine Prod.ext hu (Prod.ext (gradient_eq h hd.greatest w hq ht y) ?_)
  funext j
  change w.J q • fderiv ℝ d.sol (w.base q y) (e (some j.succ)) = 0
  rw [Window.base,PlaneInvariant.transverse hd.greatest _ hx hp j,smul_zero]

theorem smooth_physical (y : Y 2) :
    ContDiffAt ℝ ∞ d.sol (w.base q y) ∧
    ∀ᶠ p in 𝓝 (w.base q y), Divergence.SolvesAt d.sol p := by
  have hp : PlaneFlow.Below T (planeProj (w.base q y)) := by
    rw [Window.base,planeProj_event,(w.physical hq ht).1]
    exact (h.attained_in (half_sub (w.earlier hq ht))).below
  have h₀ : 0 < time 2 (w.base q y) := by
    rw [Window.base,time_event]
    exact (show (0:ℝ) < 73 by norm_num).trans_le ((h.formation.late i).trans hq.1.1.le)
  let f := h.formation.regular.development h.formation.safe
  have hg : d.sol =ᶠ[𝓝 (w.base q y)] planeLift U :=
    eventually_of_mem (f.nhds_of_pos hp h₀) fun _ h' => (hd.greatest f).2 h'
  have hc : ContDiffAt ℝ ∞ (planeLift U) (w.base q y) :=
    ((h.formation.regular.smooth _ hp).self_of_nhds).comp _ planeProj.contDiff.contDiffAt
  exact ⟨hc.congr_of_eventuallyEq hg, MaterialPath.solves_near d (Subset.refl Ω)
    (incoming_physical h hd w hq ht y).1 h₀⟩

theorem forward_eq (y : Y 2) :
    PressureRows.forward d.sol (row (denom i ε)) w.origin (w.base q y) = event q.1 q.2 y := by
  have he := w.normalization hq
  rw [map_sub] at he
  have hz : row (denom i ε) (d.sol (w.base q y)) - w.origin = q.2 := by
    rw [Window.base,(incoming_physical h hd w hq ht y).2]
    exact he
  rw [PressureRows.forward,hz,PressureRows.label,Window.base,long_event]
  unfold event PressureRows.db Divergence.dx
  module

/-- The derivative test for a nearby physical field is expressed in
terms of its spatial jet at the point p. -/
def Nearby (d : Development (planeProblem ε)) (w : Reference ε η R U τ a x i)
    (s : Selection i (w.ch.state (τ i,a i)) (denom i ε)) (ρ : ℝ) (q : Point) : Prop :=
      0 < w.J q ∧ ∀ y : Y 2, ∀ (v : Divergence.Field) (p : Space 2),
      ContDiffAt ℝ 2 v p → (∀ᶠ z in 𝓝 p, Divergence.SolvesAt v z) →
      dist (weighted (w.J q) (jetAt v p))
        (weighted (w.J q) (jetAt d.sol (w.base q y))) < ρ →
      ∀ c : ℝ, ∃ Φ : Divergence.Scalar,
        PressureRows.Chart.WithGap ⟨v,Φ,s.e⟩ c p s.δ ∧
        w.J q/2 < PressureRows.D PressureRows.db Φ
          (PressureRows.forward v s.e.ℓ c p) ∧
        PressureRows.D PressureRows.db Φ (PressureRows.forward v s.e.ℓ c p) < 2*w.J q

omit hq ht in
/-- The estimate on the physical jet allows a difference of order
ρ/J in each physical spatial derivative. The perturbed field has its
own pressure coordinate. Its base event need not agree with that of the
plane solution. -/
theorem perturbation (s : Selection i (w.ch.state (τ i,a i)) (denom i ε)) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ q : Point, dist q (τ i,0) < δ → q.1 < τ i →
      q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R ∧ Nearby d w s ρ q := by
  obtain ⟨ρ,hρ,hs⟩ := s.weighted_patch
  obtain ⟨δ,hδ,hc⟩ := w.near_contact s (half_pos hρ)
  refine ⟨δ,ρ/2,hδ,half_pos hρ,?_⟩
  intro q hq' ht'
  obtain ⟨ho,hv⟩ := hc q hq' ht'
  refine ⟨ho,w.J_pos ho ht',?_⟩
  intro y v p hp hsol hclose c
  rw [weighted_eq h hd w ho ht' y] at hclose
  refine hs (w.J_pos ho ht') ?_ hp hsol c
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hclose hv).trans_eq (add_halves ρ))

/-- Once a scalar inverse has been obtained from the physical field,
the reference pressure coordinate agrees with it at this event. -/
theorem at_reference (s : Selection i (w.ch.state (τ i,a i)) (denom i ε)) (y : Y 2)
    {Φ : Divergence.Scalar}
    (hp : PressureRows.Chart.Patch ⟨d.sol,Φ,s.e⟩ w.origin (w.base q y)) :
    Φ (event q.1 q.2 y) = w.Φ q ∧
    PressureRows.D PressureRows.db Φ (event q.1 q.2 y) = w.J q := by
  have hc : PressureRows.forward d.sol s.e.ℓ w.origin (w.base q y) = event q.1 q.2 y :=
    by rw [s.branch.signed,forward_eq h hd w hq ht]
  have hΦ : Φ (PressureRows.forward d.sol s.e.ℓ w.origin (w.base q y)) =
      PressureRows.label (w.base q y) := hp.anchor
  rw [hc,PressureRows.label,Window.base,long_event] at hΦ
  refine ⟨hΦ,?_⟩
  have hJ : PressureRows.D PressureRows.db Φ
      (PressureRows.forward d.sol s.e.ℓ w.origin (w.base q y)) =
      (PressureRows.pressureX s.e.ℓ (jetAt d.sol (w.base q y)))⁻¹ :=
    hp.spacing (hp.smooth_at.differentiableAt (by decide)) hp.pressure_pos.ne'
  have hunit : row (denom i ε) (w.N q) = 1 := by
    change (denom i ε)⁻¹ * w.N q MHD.p = 1
    rw [w.N_pressure hq,inv_mul_cancel₀ w.ne]
  have hmul := congrArg (row (denom i ε)) (gradient_eq h hd.greatest w hq ht y)
  rw [map_smul,smul_eq_mul,hunit] at hmul
  rw [hc,s.branch.signed] at hJ
  exact hJ.trans (inv_eq_of_mul_eq_one_left hmul)

/-- The inverse agrees with the plane chart on a neighborhood, including
both transverse directions. In particular the spacing agrees throughout
that neighborhood. -/
theorem agree (s : Selection i (w.ch.state (τ i,a i)) (denom i ε)) (y : Y 2)
    {Φ : Divergence.Scalar}
    (hp : PressureRows.Chart.Patch ⟨d.sol,Φ,s.e⟩ w.origin (w.base q y)) :
    ∀ᶠ z in 𝓝 (event q.1 q.2 y),
      Φ z = w.Φ (planeProj z) ∧ PressureRows.D PressureRows.db Φ z = w.J (planeProj z) := by
  let z₀ := event q.1 q.2 y
  let A := outgoing (Ioc ((timingData i).time ε-η) (τ i)) R
  have ha : A ∈ 𝓝 q := prod_mem_nhds (Ioc_mem_nhds hq.1.1 ht) (isOpen_Ioo.mem_nhds hq.2)
  have hr : Tendsto planeProj (𝓝 z₀) (𝓝 q) := by
    simpa only [z₀,planeProj_event,Prod.mk.eta] using planeProj.continuous.tendsto z₀
  have hΦ : Tendsto (fun z => w.Φ (planeProj z)) (𝓝 z₀) (𝓝 (w.Φ q)) :=
    ((w.smooth_Φ.continuousOn q hq).continuousAt ha).tendsto.comp hr
  have ht₀ : Tendsto (fun z => (planeProj z).1) (𝓝 z₀) (𝓝 q.1) :=
    continuous_fst.continuousAt.tendsto.comp hr
  have hy : Tendsto (FullAtlas.transverse (n := 2)) (𝓝 z₀) (𝓝 y) := by
    simpa only [z₀,transverse_event] using
      (continuous_transverse (n := 2)).continuousAt.tendsto (x := z₀)
  have hb : Tendsto (fun z => w.base (planeProj z) (FullAtlas.transverse z))
      (𝓝 z₀) (𝓝 (w.base q y)) :=
    ((ht₀.smul tendsto_const_nhds).add (hΦ.smul tendsto_const_nhds)).add
      (continuous_liftY.continuousAt.tendsto.comp hy)
  filter_upwards [hr.eventually (eventually_mem_set.mpr ha),ht₀.eventually (gt_mem_nhds ht),
    hb.eventually hp.nearby] with z hz hz' hp'
  have h₁ := at_reference h hd w hz hz' s (FullAtlas.transverse z) hp'
  rw [show event (planeProj z).1 (planeProj z).2 (FullAtlas.transverse z) = z from
    event_coordinates z] at h₁
  exact h₁

/-- An actual normalized eigenbranch, a uniform neighborhood of the
rescaled jets, and agreement with the pressure chart of the same
greatest development. -/
structure Local (d : Development (planeProblem ε)) (w : Reference ε η R U τ a x i)
    (s : Selection i (w.ch.state (τ i,a i)) (denom i ε)) (δ ρ : ℝ) : Prop where
  size : 0 < δ
  tolerance : 0 < ρ
  perturb : ∀ q : Point, dist q (τ i,0) < δ → q.1 < τ i → Nearby d w s ρ q
  plane : ∀ q : Point, dist q (τ i,0) < δ → q.1 < τ i → ∀ y : Y 2,
    ∃ Φ : Divergence.Scalar,
      PressureRows.Chart.WithGap ⟨d.sol,Φ,s.e⟩ w.origin (w.base q y) s.δ ∧
      ∀ᶠ z in 𝓝 (event q.1 q.2 y),
        Φ z = w.Φ (planeProj z) ∧ PressureRows.D PressureRows.db Φ z = w.J (planeProj z)

omit hq ht in
theorem charts :
    ∃ (s : Selection i (w.ch.state (τ i,a i)) (denom i ε)) (δ ρ : ℝ), Local d w s δ ρ := by
  obtain ⟨s⟩ := PressureRows.selection i
    (w.domain (show (τ i,a i) ∈ closed _ _ _ from
      ⟨right_mem_Ioc.mpr w.ch.start,middle _⟩)) w.ne
  obtain ⟨δ,ρ,hδ,hρ,hp⟩ := perturbation h hd w s
  refine ⟨s,δ,ρ,hδ,hρ,fun q hq ht => (hp q hq ht).2,?_⟩
  intro q hq ht y
  obtain ⟨ho,hn⟩ := hp q hq ht
  obtain ⟨hu,hs⟩ := smooth_physical h hd w ho ht y
  obtain ⟨Φ,hΦ,_⟩ := hn.2 y d.sol (w.base q y) (hu.of_le (by decide)) hs
    (by rwa [dist_self]) w.origin
  exact ⟨Φ,hΦ,agree h hd w ho ht s y hΦ.toPatch⟩

end Reference

namespace Reference.Local

theorem restrict {w : Reference ε η R U τ a x i}
    {s : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
    {δ ρ δ' ρ' : ℝ} (h : Local d w s δ ρ)
    (hd : 0 < δ') (hr : 0 < ρ') (hd' : δ' ≤ δ) (hr' : ρ' ≤ ρ) :
    Local d w s δ' ρ' := by
  refine ⟨hd,hr,?_,fun q hq => h.plane q (hq.trans_le hd')⟩
  intro q hq ht
  obtain ⟨hj,hp⟩ := h.perturb q (hq.trans_le hd') ht
  exact ⟨hj,fun y v p hu hs hc => hp y v p hu hs (hc.trans_le hr')⟩

end Reference.Local

private theorem four_lower (f : Family → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  have hne : (Finset.univ : Finset Family).Nonempty := ⟨.rightFast,Finset.mem_univ _⟩
  exact ⟨Finset.univ.inf' hne f,(Finset.lt_inf'_iff hne).mpr fun i _ => hf i,
    fun i => Finset.inf'_le f (Finset.mem_univ i)⟩

/-- The four relevant neighborhoods belong to one greatest development.
For fixed amplitude the same two radii work for every family and every
transverse point, with no lower cutoff on the reference spacing. -/
theorem local_reference :
    ∃ (B r R : ℝ) (C : Family → ℝ), 0 < B ∧ 0 < r ∧ r ≤ 1 ∧ R ∈ Ioo (0:ℝ) (1/2) ∧
      (∀ i, 0 < C i) ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d, ∃ δ ρ : ℝ,
        PlaneConclusion ε 1 B r C T U τ a x d ∧ 0 < δ ∧ 0 < ρ ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, Realized ε 1 B r R C T U τ a x d i w ∧
          ∃ s : Selection i (w.ch.state (τ i,a i)) (denom i ε), Reference.Local d w s δ ρ := by
  obtain ⟨B,r,R,C,hB,hr,hr',hR,hC,h⟩ := plane_reference
  refine ⟨B,r,R,C,hB,hr,hr',hR,hC,?_⟩
  filter_upwards [h] with ε he
  obtain ⟨T,U,τ,a,x,d,hd,h₀⟩ := he
  choose w hw using h₀
  choose s δ ρ hs using fun i => Reference.charts (hw i).ready hd (w i)
  obtain ⟨δ',hd',hm⟩ := four_lower δ fun i => (hs i).size
  obtain ⟨ρ',hp',hn⟩ := four_lower ρ fun i => (hs i).tolerance
  exact ⟨T,U,τ,a,x,d,δ',ρ',hd,hd',hp',fun i =>
    ⟨w i,hw i,s i,(hs i).restrict hd' hp' (hm i) (hn i)⟩⟩

end MHDFourCusp.Terminal
