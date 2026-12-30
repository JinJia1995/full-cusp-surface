import MHDFourCusp.TiltedRowData
import MHDFourCusp.TiltedRowFixed
import MHDFourCusp.TiltedRowClock
import MHDFourCusp.TiltedRowCurvature

/-!
# Deriving the pointwise hypotheses from fixed data

The normalized coefficient and clock bounds are chosen on fixed
compact sets. A first-order bound in the physical variables controls
all unscaled coefficients. The spatial price may come from a closed
cell, or from a second jet on a segment of radius ρ√J.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology Set
open PressureRows (Axis D dy db clockChange)
open PressureEnergy (Fields)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

/-- A positive segment and two derivatives at the tilted time.
The low bound on the segment can be taken with the same exponent
as in the center bootstrap. -/
def SpatialLow (ρ : ℝ) : Prop :=
  ∀ i : Index, i ≠ none → ∀ s ∈ Icc (-1:ℝ) 1,
    let y := spacingSegment d.x i d.J ρ s
    0 ≤ d.q.J (d.F y) ∧ ContDiffAt ℝ ∞ d.zN y ∧ ‖jet [i,i] d.zN y‖ ≤ d.U

theorem spatial_low_of_jets {ρ : ℝ} (hN : 3 ≤ d.N)
    (h : ∀ i : Index, i ≠ none → ∀ s ∈ Icc (-1:ℝ) 1,
      let y := spacingSegment d.x i d.J ρ s
      0 ≤ d.q.J (d.F y) ∧ ContDiffAt ℝ ∞ d.zN y ∧
        ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
          d.m ^ low β * ‖jet β d.zN y‖ ≤ d.U) : d.SpatialLow ρ := by
  intro i hi s hs
  obtain ⟨hp,hz,hjet⟩ := h i hi s hs
  exact ⟨hp,hz,low_order_two d.zN _ i hN hjet⟩

/-- Pointwise hypotheses shared by the two ways of pricing the spacing. -/
structure FixedCore (ψ : Point → ℝ) (X : Set Point) (W₀ : Set Q) (D₀ B₀ ρ : ℝ) : Prop where
  region : NormalRows.Region (symbols d.e) d.K W₀
  coefficients : RowCoefficients d.e d.K d.N D₀ d.U d.G₀ d.P d.A₀ d.CF d.CO d.K₀ d.K₁ d.K₂
  clock : RowClockBounds d.t ψ X d.N d.G₀ B₀ d.Γ
  mask : rowMaskCost ≤ d.P₀
  parameter : max d.U B₀ ≤ d.B
  radius : 0 < ρ
  curvature : spacingDerivativeCost ρ d.U ≤ d.H₁
  profile : d.g = lowerLapse ψ d.ε
  profile_smooth : ContDiff ℝ ∞ ψ
  profile_time : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y
  profile_normal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y
  point : d.x ∈ X
  order : 1 ≤ d.N
  amp : 0 < d.ε
  amp_le : d.ε ≤ 1
  units : d.q.e = d.e.scaled d.ε
  lower : 0 < d.m
  min : d.m ≤ d.J
  spacing : d.J ≤ 1
  lapse : 1/2 ≤ d.g d.x
  time : d.t dt = 1
  normal : d.t db = 0
  side : ∀ i : Axis, d.t (dy i) = 0
  smooth : PressureWord.Smooth d.q d.p
  test : StripNorm.UniformTest (symbols d.e) Top.form d.K d.M d.L
  center : d.zN d.x ∈ d.K
  speed : ∀ i : Axis, PressureEnergy.axis (d.f.U d.p) i.succ ≤ 7/4
  tilt : ∑ i, |d.a i| ≤ 1/4
  drift : ∀ i : Axis, |d.G.d i d.p| ≤ 7/4
  physical_low : SmallCoefficient.Low d.q d.p d.ε D₀
  low_one : 1 ≤ d.U
  low_jets : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
    d.m ^ low β * ‖jet β d.zN d.x‖ ≤ d.U

/-- Original segment-based hypotheses. -/
structure Fixed (ψ : Point → ℝ) (X : Set Point) (W₀ : Set Q) (D₀ B₀ ρ : ℝ) : Prop
    extends d.FixedCore ψ X W₀ D₀ B₀ ρ where
  spatial : d.SpatialLow ρ

variable {ψ : Point → ℝ} {X : Set Point} {W₀ : Set Q} {D₀ B₀ ρ : ℝ}

theorem fixed_smooth_clock (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) : ContDiff ℝ ∞ d.g := by
  rw [h.profile]
  exact (contDiff_const (c := (1:ℝ))).add
    ((contDiff_const (c := d.ε)).mul h.profile_smooth)

theorem fixed_clock_t (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) (y : Point) (s : ℝ) :
    d.g (y + s • dt) = d.g y := by
  rw [h.profile,lowerLapse,lowerLapse,h.profile_time]

theorem fixed_clock_b (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) (y : Point) (s : ℝ) :
    d.g (y + s • db) = d.g y := by
  rw [h.profile,lowerLapse,lowerLapse,h.profile_normal]

theorem fixed_smooth_F (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) : ContDiffAt ℝ ∞ d.F d.x := by
  have hg := d.fixed_smooth_clock h
  change ContDiffAt ℝ ∞ (fun y => y + (d.t y * (d.g y - 1)) • dt + d.d₀) d.x
  have h₀ : ContDiffAt ℝ ∞ (fun y => d.t y * (d.g y - 1)) d.x :=
    d.t.contDiff.contDiffAt.mul (hg.contDiffAt.sub (contDiffAt_const (c := (1:ℝ))))
  exact (contDiffAt_id.add (h₀.smul (contDiffAt_const (c := dt)))).add
    (contDiffAt_const (c := d.d₀))

theorem fixed_smooth_z (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) : ContDiffAt ℝ ∞ d.z d.x :=
  h.smooth.packed.comp d.x (d.fixed_smooth_F h)

theorem fixed_smooth_zN (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) : ContDiffAt ℝ ∞ d.zN d.x :=
  (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x (d.fixed_smooth_z h)

theorem fixed_step (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) (i : Index) :
    ‖step i d.θ d.x‖ ≤ d.B := by
  have hg := d.fixed_smooth_clock h
  have ha := clock_slope_smooth d.t d.g (x := d.x) hg.contDiffAt
  have hd := h.clock.derivative h.amp.le h.amp_le h.point i
  rw [← h.profile] at hd
  exact (row_parameter_step d.zN d.g (lowerClockSlope d.t d.g) d.x i h.order
    ((d.fixed_smooth_zN h).differentiableAt (by simp)) (hg.differentiable (by simp) _)
    (ha.differentiableAt (by simp)) h.low_jets hd.1 hd.2).trans h.parameter

theorem fixed_spacing (h : d.Fixed ψ X W₀ D₀ B₀ ρ) (i : Index) (hi : i ≠ none) :
    |step i (d.q.J ∘ d.F) d.x| ≤ d.H₁ * Real.sqrt d.J := by
  have hp : 0 < d.J := h.lower.trans_le h.min
  have hs : |step i (d.q.J ∘ d.F) d.x| ≤ spacingDerivativeCost ρ d.U * Real.sqrt d.J :=
    packed_spacing_derivative d.zN d.x i h.radius (zero_le_one.trans h.low_one) hp (h.spatial i hi)
  exact hs.trans (mul_le_mul_of_nonneg_right h.curvature (Real.sqrt_nonneg _))

theorem fixed_physical (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) :
    SmallChange.Bounds d.q d.p d.ε d.P :=
  h.coefficients.physical (q := d.q) (p := d.p) h.amp h.amp_le h.units h.smooth
    h.center h.spacing h.physical_low

theorem fixed_metric (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) :
    ‖d.f.A d.p‖ ≤ d.A₀ := by
  change ‖Top.form (d.zN d.x)‖ ≤ d.A₀
  exact h.coefficients.metric _ h.center

theorem fixed_valid (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) :
    ∀ᶠ y in 𝓝 d.x, d.q.Valid (d.F y) :=
  (d.fixed_smooth_F h).continuousAt.tendsto.eventually h.smooth.valid_germ

theorem fixed_normalized (h : d.FixedCore ψ X W₀ D₀ B₀ ρ) :
    ∀ᶠ y in 𝓝 d.x, (symbols d.e).RegularAt (d.zN y) := by
  have hm : ∀ᶠ y in 𝓝 d.x, d.zN y ∈ W₀ :=
    (d.fixed_smooth_zN h).continuousAt.tendsto.eventually
      (h.region.domain.mem_nhds (h.region.inside h.center))
  exact hm.mono fun _ hy => h.region.smooth _ hy

/-- The parameter derivative and spatial spacing derivative need not be
priced by the half-order jet constant. In particular they may be fixed
before choosing the truncation order. -/
theorem regular_of_fixed_at_cost (h : d.FixedCore ψ X W₀ D₀ B₀ ρ)
    {B H : ℝ} (hH : 0 ≤ H)
    (hs : ∀ i : Index, i ≠ none →
      |step i (d.q.J ∘ d.F) d.x| ≤ H * Real.sqrt d.J)
    (hp : ∀ i : Index, ‖step i d.θ d.x‖ ≤ B)
    (hmul : |d.f.m d.p| * PressureEnergy.bound (d.f.U d.p) (d.f.K d.p) (d.f.Λ d.p) ≤ 1/2) :
    ({d with B := B, H₁ := H} : NativeData).Regular := by
  have hg := d.fixed_smooth_clock h
  have hi (y : Point) : d.g (clockChange d.t dt d.g y) = d.g y :=
    d.fixed_clock_t h y (d.t y * (d.g y - 1))
  have hx : 0 < d.g d.x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h.lapse
  have hn : ∀ᶠ y in 𝓝 d.x, d.g y ≠ 0 := hg.continuous.continuousAt.eventually_ne hx.ne'
  have hz := d.fixed_smooth_z h
  have ha := clock_slope_smooth d.t d.g (x := d.x) hg.contDiffAt
  have hG := h.clock.lapse h.amp.le h.amp_le h.point
  rw [← h.profile] at hG
  obtain ⟨h₀,h₁,h₂⟩ := h.coefficients.first (d.θ d.x) h.center h.lapse
    ((le_abs_self _).trans hG) h.tilt
  have hb := h.clock.branches h.amp.le h.amp_le h.point
  rw [← h.profile] at hb
  exact {
    amp := h.amp
    amp_le := h.amp_le
    units := h.units
    lower := h.lower
    min := h.min
    spacing := h.spacing
    lapse := hx
    lapse_le := hG
    time := h.time
    normal := h.normal
    side := h.side
    clock := hn.mono fun y hy => ⟨hg.differentiable (by simp) y,
      invariant_derivative d.g y dt (hg.differentiable (by simp) y) (d.fixed_clock_t h y),
      invariant_derivative d.g y db (hg.differentiable (by simp) y) (d.fixed_clock_b h y),hy⟩
    valid := d.fixed_valid h
    inverse := hn.mono fun y hy => ⟨hy,hi y⟩
    smooth := h.smooth
    state_smooth := hz
    clock_smooth := hg.contDiffAt
    slope_smooth := contDiffAt_pi.mp ha
    word_diff := fun α _ => inverse_word_diff d.t d.d₀ d.g d.x α (state d.q)
      h.time hx hg (hi d.x) hz
    normalized := d.fixed_normalized h
    test := h.test
    center := h.center
    physical := d.fixed_physical h
    metric := d.fixed_metric h
    speed := h.speed
    tilt := h.tilt
    drift := h.drift
    multiplier := hmul
    low_one := h.low_one
    low_jets := h.low_jets
    composition := h.coefficients.composition
    mask := fun ν => (row_mask_bound ν).trans h.mask
    branches := hb h.lapse h.tilt
    spacing_nonneg := hH
    spacing_deriv := hs
    parameter_deriv := hp
    unit_value := h₀
    unit_deriv := h₁
    op_deriv := h₂ }

theorem regular_of_fixed (h : d.Fixed ψ X W₀ D₀ B₀ ρ)
    (hmul : |d.f.m d.p| * PressureEnergy.bound (d.f.U d.p) (d.f.K d.p) (d.f.Λ d.p) ≤ 1/2) :
    d.Regular := by
  have hH : 0 ≤ d.H₁ := by
    have hU := zero_le_one.trans h.low_one
    have hρ := h.radius
    exact le_trans (by unfold spacingDerivativeCost; positivity) h.curvature
  exact d.regular_of_fixed_at_cost h.toFixedCore hH (d.fixed_spacing h)
    (d.fixed_step h.toFixedCore) hmul

/-- The spacing and first-order prices are independent of the larger
half-order jet budget. No extension of the spatial slice is used here. -/
theorem regular_of_directional_jets (h : d.FixedCore ψ X W₀ D₀ B₀ ρ)
    {V : ℝ} (hV : 0 ≤ V) (h₁ : ∀ i : Index, ‖step i d.zN d.x‖ ≤ V)
    (hs : ∀ i : Index, i ≠ none →
      |step i (d.q.J ∘ d.F) d.x| ≤ spacingDerivativeCost ρ V * Real.sqrt d.J)
    (hmul : |d.f.m d.p| * PressureEnergy.bound (d.f.U d.p) (d.f.K d.p) (d.f.Λ d.p) ≤ 1/2) :
    ({d with B := max V B₀, H₁ := spacingDerivativeCost ρ V} : NativeData).Regular := by
  have hρ := h.radius
  refine d.regular_of_fixed_at_cost h (by unfold spacingDerivativeCost; positivity) hs ?_ hmul
  · intro i
    have hg := d.fixed_smooth_clock h
    have ha := clock_slope_smooth d.t d.g (x := d.x) hg.contDiffAt
    have hd := h.clock.derivative h.amp.le h.amp_le h.point i
    rw [← h.profile] at hd
    have he : step i d.θ d.x = (step i d.zN d.x,step i d.g d.x,
        step i (lowerClockSlope d.t d.g) d.x) :=
      ((PressureRows.HasD.eval ((d.fixed_smooth_zN h).differentiableAt (by simp))
        (Cartesian.e i)).prod ((PressureRows.HasD.eval (hg.differentiable (by simp) d.x)
        (Cartesian.e i)).prod (PressureRows.HasD.eval (ha.differentiableAt (by simp))
        (Cartesian.e i)))).value
    rw [he,Prod.norm_def,Prod.norm_def (step i d.g d.x,step i (lowerClockSlope d.t d.g) d.x)]
    exact max_le_max (h₁ i) (max_le hd.1 hd.2)

/-- The original whole-segment test implies the same directional price. -/
theorem regular_of_two_jets (h : d.Fixed ψ X W₀ D₀ B₀ ρ)
    {V : ℝ} (hV : 0 ≤ V) (h₁ : ∀ i : Index, ‖step i d.zN d.x‖ ≤ V)
    (h₂ : ∀ i : Index, i ≠ none → ∀ s ∈ Icc (-1:ℝ) 1,
      ‖jet [i,i] d.zN (spacingSegment d.x i d.J ρ s)‖ ≤ V)
    (hmul : |d.f.m d.p| * PressureEnergy.bound (d.f.U d.p) (d.f.K d.p) (d.f.Λ d.p) ≤ 1/2) :
    ({d with B := max V B₀, H₁ := spacingDerivativeCost ρ V} : NativeData).Regular := by
  refine d.regular_of_directional_jets h.toFixedCore hV h₁ ?_ hmul
  intro i hi
  apply packed_spacing_derivative d.zN d.x i h.radius hV (h.lower.trans_le h.min)
  intro s hs
  exact ⟨(h.spatial i hi s hs).1,(h.spatial i hi s hs).2.1,h₂ i hi s hs⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.regular_of_fixed
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.regular_of_two_jets
