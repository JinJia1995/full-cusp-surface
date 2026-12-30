import MHDFourCusp.TiltedJointInputData
import MHDFourCusp.TiltedMaterialBox
import MHDFourCusp.TiltedRowFixedWork
import MHDFourCusp.TiltedMetricSlope
import MHDFourCusp.SmallJetTransport

/-!
# Material controls on an entrance-relative pressure prefix

There are two low-jet budgets. Only the first and second jets, bounded
by V, are used in the critical transport constant. The weighted jets
through half the order have a separate budget U, chosen after N. The
normal multiplier can then pay the order-dependent sum of row errors.
-/
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open LowerMaterial
open PressureRows (Axis D dy db Eigen HasD)
open PressureEnergy (Box event)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The compact controls are the same at every event and every amplitude.
The last two equalities keep the transport cost independent of w.low. -/
structure RowBounds.Calibration (w : RowBounds) (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ)
    (X : Set Point) (W : Set Q) (N : ℕ) (M L P A H R D V ρ B₀ : ℝ) : Prop where
  region : NormalRows.Region (symbols w.e) w.region W
  test : StripNorm.UniformTest (symbols w.e) Top.form w.region M L
  derivatives : ∀ z ∈ w.region, fieldDerivativeNorm metric z.1 ≤ H
  separation : LowerMatrix.Separation w.e w.region R
  clock : RowClockBounds t ψ X N w.lapse B₀ w.branch
  coefficients : RowCoefficients w.e w.region N D w.low w.lapse P A w.force w.op
    w.unit w.unitD w.tiltedD
  mask : rowMaskCost ≤ w.mask
  radius : 0 < ρ
  major : 1 ≤ V
  low : V ≤ w.low
  parameter : w.derivative = max V B₀
  curvature : w.spacing = spacingDerivativeCost ρ V

/-- All constants in the local and metric charges are outside the
quantifiers on N and U. In particular P comes from the physical range,
not from an order-dependent composition estimate. -/
theorem material_before_order_family {e : Eigen} {K W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) {D V ρ : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hX : IsCompact X)
    (hD : 1 ≤ D) (hV : 1 ≤ V) (hρ : 0 < ρ) :
    ∃ M L P A H R G B₀ B T : ℝ, 1 ≤ P ∧ 0 ≤ A ∧ 0 ≤ H ∧ 0 ≤ G ∧ 0 ≤ B ∧ 0 ≤ T ∧
      StripNorm.UniformTest (symbols e) Top.form K M L ∧
      localTest M L P A B T ∧
      ∀ (N : ℕ) (U : ℝ), V ≤ U → ∃ w : RowBounds,
        w.e = e ∧ w.region = K ∧ w.low = U ∧ w.lapse = G ∧ w.cutDerivativeCost P H = B ∧
        ∀ ψ, Ξ.Mem ψ → w.Calibration t ψ X W N M L P A H R D V ρ B₀ := by
  obtain ⟨M,L,ht⟩ := StripNorm.uniform_test (S := Top.form) reg
    (fun z hz => ((metric_smooth (hΩ z hz)).comp z contDiffAt_fst).continuousAt.continuousWithinAt)
    (fun z hz => metric_pos (hΩ z hz)) (fun z _ => metric_comm z.1)
  obtain ⟨A,hA,H,hH,hm⟩ := metric_state_compact reg.compact hΩ
  obtain ⟨R,hr⟩ := LowerMatrix.separation reg
  obtain ⟨P,hP,hp⟩ := SmallChange.uniform (physical_region reg) hD
  obtain ⟨G₀,B₀,_,hg⟩ := row_clock_family t Ξ 0 hX
  let G := max 0 G₀
  let B := cutCost P (geometryCost P G (max V B₀) (spacingDerivativeCost ρ V))
    (H * (3 * max V B₀))
  have hG : 0 ≤ G := le_max_left _ _
  have hp₀ := zero_le_one.trans hP
  have hv₀ := zero_le_one.trans hV
  have hB : 0 ≤ B := by
    unfold B cutCost geometryCost spacingDerivativeCost materialRateCost
      materialProjectionCost pCost slopeCost alongCost
    positivity
  obtain ⟨T,hT,hlocal⟩ := local_test_exists (zero_le_one.trans ht.metric) hp₀ hA hB M
  refine ⟨M,L,P,A,H,R,G,B₀,B,T,hP,hA,hH,hG,hB,hT,ht,hlocal,?_⟩
  intro N U hU
  obtain ⟨_,_,Γ,ha⟩ := row_clock_family t Ξ N hX
  obtain ⟨CF,CO,K₀,K₁,K₂,hc,_,_,_,hf⟩ := row_uniform_constants e (N-1) U G
    reg.compact (fun z hz => reg.smooth z (reg.inside hz)) (hv₀.trans hU)
  let w : RowBounds := ⟨e,K,U,CF,CO,G,rowMaskCost,Γ,max V B₀,spacingDerivativeCost ρ V,K₀,K₁,K₂⟩
  refine ⟨w,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro ψ hmem
  have hg := hg ψ hmem
  have ha := ha ψ hmem
  refine ⟨reg,ht,fun z hz => (hm z hz).2,hr,?_,?_,le_rfl,
    hρ,hV,hU,rfl,rfl⟩
  · exact ⟨fun he he₁ hx => (hg.lapse he he₁ hx).trans (le_max_right _ _),
      hg.derivative,ha.branches⟩
  · refine ⟨?_,fun z hz => (hm z hz).1,hc,hf⟩
    intro q p ε he he₁ heq h hz hJ hd
    exact hp he he₁ heq h (physical_range_mem he he₁ hz) hJ hd

theorem material_before_order {e : Eigen} {K W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) {D V ρ : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ)
    (hD : 1 ≤ D) (hV : 1 ≤ V) (hρ : 0 < ρ) :
    ∃ M L P A H R G B₀ B T : ℝ, 1 ≤ P ∧ 0 ≤ A ∧ 0 ≤ H ∧ 0 ≤ G ∧ 0 ≤ B ∧ 0 ≤ T ∧
      StripNorm.UniformTest (symbols e) Top.form K M L ∧
      localTest M L P A B T ∧
      ∀ (N : ℕ) (U : ℝ), V ≤ U → ∃ w : RowBounds,
        w.e = e ∧ w.region = K ∧ w.low = U ∧ w.lapse = G ∧ w.cutDerivativeCost P H = B ∧
        w.Calibration t ψ X W N M L P A H R D V ρ B₀ := by
  obtain ⟨M,L,P,A,H,R,G,B₀,B,T,hP,hA,hH,hG,hB,hT,ht,hl,cal⟩ :=
    material_before_order_family t (.fixed ψ hψ) reg hΩ hX hD hV hρ
  refine ⟨M,L,P,A,H,R,G,B₀,B,T,hP,hA,hH,hG,hB,hT,ht,hl,?_⟩
  intro N U hu
  obtain ⟨w,we,wK,wu,wg,wb,h⟩ := cal N U hu
  exact ⟨w,we,wK,wu,wg,wb,h ψ (ClockProfiles.fixed_mem ψ hψ)⟩

variable {k : Cut} {b : Box} {w : RowBounds} {m : ℝ → ℝ}
    {x : Point} {ψ : Point → ℝ} {X : Set Point} {W : Set Q}
    {ε M L c P A H R D V ρ B₀ G₀ L₁ H₁ Λ ν₀ Δ : ℝ}

/-- Legacy test on a segment of radius ρ√J. -/
def SegmentJets (k : Cut) (x : Point) (ε ρ V : ℝ) : Prop :=
  ∀ i : Index, i ≠ none → ∀ s ∈ Icc (-1:ℝ) 1,
    let y := spacingSegment x i (k.q.J (k.F x)) ρ s
    Smooth k.q (k.F y) ∧ ‖jet [i,i] (k.normalizedTrace ε) y‖ ≤ V

/-- The estimate consumed by the transport row. Unlike a segment test,
it need not refer to any point outside the spatial cell. -/
def DirectionalJets (k : Cut) (x : Point) (ρ V : ℝ) : Prop :=
  ∀ i : Index, i ≠ none →
    |step i (k.q.J ∘ k.F) x| ≤ spacingDerivativeCost ρ V * Real.sqrt (k.q.J (k.F x))

theorem SegmentJets.directional (h : k.SegmentJets x ε ρ V) (hr : 0 < ρ)
    (hV : 0 ≤ V) (hJ : 0 < k.q.J (k.F x)) (hg : ContDiff ℝ ∞ k.g) :
    k.DirectionalJets x ρ V := by
  have hF : ContDiff ℝ ∞ k.F := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiff_id.add ((k.t.contDiff.mul
      (hg.sub contDiff_const)).smul contDiff_const)).add contDiff_const
  intro i hi
  apply packed_spacing_derivative (k.normalizedTrace ε) x i hr hV hJ
  intro s hs
  obtain ⟨hy,h₂⟩ := h i hi s hs
  exact ⟨hy.valid.positive.le,(LowerMatrix.normalized_smooth ε).contDiffAt.comp _
    (hy.packed.comp _ hF.contDiffAt),h₂⟩

/-- Genuine pressure data and derivatives; there is no differentiated
equation, bound on a row error, or inverse estimate in this input. -/
structure PressureJets (k : Cut) (w : RowBounds) (x : Point) (m ε V ρ : ℝ) : Prop where
  chart : ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)
  center : k.normalizedTrace ε x ∈ w.region
  positive : 0 < m
  minimum : m ≤ k.q.J (k.F x)
  upper : k.q.J (k.F x) ≤ 1
  first : ∀ i : Index, ‖step i (k.normalizedTrace ε) x‖ ≤ V
  spatial : k.DirectionalJets x ρ V ∨ k.SegmentJets x ε ρ V
  jets : ∀ β : Word, β.length ≤ k.N → 2*β.length ≤ k.N+1 →
    m ^ low β * ‖jet β (k.normalizedTrace ε) x‖ ≤ w.low

theorem profile_smooth (hp : k.g = lowerLapse ψ ε) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ k.g := by
  rw [hp]
  exact (contDiff_const (c := (1:ℝ))).add ((contDiff_const (c := ε)).mul hψ)

/-- Both the drift and all three speed estimates follow from one fixed
ball; 7/4 is strictly above the rest speed √3. -/
theorem material_speed_radius :
    ∃ r > (0:ℝ), ∀ u : State, dist u MHD.rest ≤ r → ∀ j, PressureEnergy.axis u j ≤ 7/4 := by
  obtain ⟨r,hr,_,h⟩ := ConeSpeed.closed_ball_speed
    (show Real.sqrt 3 < 7/4 by rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 7/4)]; norm_num)
  exact ⟨r,hr,fun u hu j => (h u (Metric.mem_closedBall.mpr hu) j).le⟩

theorem regular_from_jets {u : ℝ}
    (hw : w.Calibration k.t ψ X W k.N M L P A H R D V ρ B₀)
    (hp : k.g = lowerLapse ψ ε) (hψ : ContDiff ℝ ∞ ψ)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y)
    (ht : k.t dt = 1) (hb : k.t db = 0) (hy : ∀ i : Axis, k.t (dy i) = 0)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : k.q.e = w.e.scaled ε) (hN : 1 ≤ k.N)
    (hplan : LowerMatrix.Plan G₀ L₁ H₁ c Λ ν₀ Δ)
    (hν : k.ν = ν₀/ε) (hcut : LowerMatrix.Profile k.cut (Δ*ε^2))
    (hx : x ∈ X) (hl : 1/2 ≤ k.g x) (hslope : ∑ i, |k.a x i| ≤ 1/4)
    (hspeed : ∀ j, PressureEnergy.axis (k.q.U (k.F x)) j ≤ 7/4)
    (hk : ∀ i, |k.G.fields.K (k.F x) i| ≤ 1)
    (hLow : SmallCoefficient.Low k.q (k.F x) ε D)
    (hj : k.PressureJets w x u ε V ρ) :
    (k.row w x u ε M L P A).Regular := by
  let d : NativeData := { k.row w x u ε M L P A with
    B := max w.low B₀, H₁ := spacingDerivativeCost ρ w.low }
  have hs := hj.chart.self_of_nhds
  have hside (i : Axis) := hspeed i.succ
  have haxis := (hspeed 0).trans (by norm_num : (7/4:ℝ) ≤ 2)
  have hm := material_multiplier (k := k) (x := x) hs he he₁ haxis hside hk hplan hν hcut
  have hd : d.FixedCore ψ X W D B₀ ρ := by
    refine ⟨hw.region,hw.coefficients,hw.clock,hw.mask,le_rfl,hw.radius,le_rfl,
      hp,hψ,htime,hnormal,hx,hN,he,he₁,heq,hj.positive,hj.minimum,hj.upper,hl,
      ht,hb,hy,hs,hw.test,hj.center,hside,hslope,?_,hLow,hw.major.trans hw.low,hj.jets⟩
    exact fun i => (actual_clock_d_bound k.q (k.F x) hs.valid i).trans (hside i)
  have heq' : k.row w x u ε M L P A =
      ({d with B := max V B₀, H₁ := spacingDerivativeCost ρ V} : NativeData) := by
    dsimp only [d,row]
    rw [hw.parameter,hw.curvature]
  rw [heq']
  have hV := zero_le_one.trans hw.major
  have spatial : k.DirectionalJets x ρ V :=
    hj.spatial.elim id (fun seg =>
      seg.directional hw.radius hV hs.valid.positive (profile_smooth hp hψ))
  exact d.regular_of_directional_jets hd hV hj.first spatial hm

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.material_before_order
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.regular_from_jets

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.material_before_order_family
