import MHDFourCusp.TiltedMovingSoftStart
import MHDFourCusp.TiltedJointPositive
import MHDFourCusp.TiltedMaterialBox

/-!
# Uniform constants and restriction to earlier tilted times
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open MaterialShrink (energyUnits normalUnits smooth_on_slice energyUnits_lower normalUnits_upper)
open PressureEnergy (Space)
open MeasureTheory
open TerminalTrace (through)

/-- Data fixed before varying the amplitude, the tilt, the physical
solution or the end time of a positive prefix. -/
structure LayerPlan where
  N : ℕ
  w : RowBounds
  t : Point →L[ℝ] ℝ
  Ξ : ClockProfiles
  X : Set Point
  a : Space
  d : Space
  M : ℝ
  L : ℝ
  P : ℝ
  c : ℝ
  A : ℝ
  H : ℝ
  C : ℝ
  ν₀ : ℝ
  κ : ℝ
  cap : ℝ
  width : ℝ
  area : ℝ
  η : ℝ
  low : ℝ
  face : ℝ
  variation : ℝ
  entry : ℝ
  hκ : 0 < κ
  hcap : 0 ≤ cap
  hwidth : 0 < width
  harea : 0 < area
  hη : 0 < η
  hlow : 0 ≤ low
  hvar : 0 ≤ variation
  enough : low+1 ≤ w.low
  region : IsCompact w.region
  pressure : ∀ z ∈ w.region, z.1 ∈ Ω
  test : StripNorm.UniformTest (symbols w.e) Top.form w.region M L
  time : t dt = 1
  normal : t db = 0
  side : ∀ i : Axis, t (dy i) = 0
  compact : IsCompact X
  coefficients : Covers w N M L P C
  payment : 384*A*C*metricCost M L ≤ c*ν₀

/-- Only the original currents, true spacing and physical input
bounds are used. No lower energy estimates occur in this predicate. -/
structure WeightedCell (p : LayerPlan) (k : Cut) (b : Box) (μ : ℝ → ℝ) (ε : ℝ) : Prop where
  order : k.N = p.N
  time : k.t = p.t
  tilt : ∃ ψ, p.Ξ.Mem ψ ∧ (∀ z, D dt ψ z = 0) ∧ (∀ z, D db ψ z = 0) ∧ k.g = lowerLapse ψ ε
  height : k.ν = p.ν₀/ε
  size : CellSize b p.a p.d ε p.width p.area
  clock : Time.Clock μ b.start b.stop (p.κ*ε)
  cap : μ b.start ≤ p.cap*ε^51
  weight : ∀ z ∈ Icc b.lo b.hi, b.weight z ≤ 1
  variation : Hierarchy.cutVariation b ≤ p.variation
  parent : b.On (fun x => x ∈ p.X)
  lapse : b.On (fun x => 1/2 ≤ k.g x)
  initial : k.EntryLow b ε p.low
  energy : k.energy b μ b.start ≤ p.entry
  near : k.NearCell b
  regular : k.Regular b
  material : ∃ D R, k.MaterialBox b p.w μ ε p.M p.L p.c p.P p.A p.H D R
  collar : k.CollarJets b p.face
  floor : ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
    p.η*ε^4 ≤ k.q.J (k.F (event s z))

variable {p : LayerPlan} {k : Cut} {b : Box} {μ : ℝ → ℝ} {ε s : ℝ}

theorem WeightedCell.restrict (h : WeightedCell p k b μ ε) (hs : s ∈ Icc b.start b.stop) :
    WeightedCell p k (through b s hs.1) μ ε := by
  have sub : Icc b.start s ⊆ Icc b.start b.stop := Icc_subset_Icc_right hs.2
  have pre {Q : Point → Prop} (g : b.On Q) : (through b s hs.1).On Q :=
    fun v hv => g v (sub hv)
  have clock := h.clock
  obtain ⟨D,R,m⟩ := h.material
  exact ⟨h.order,h.time,h.tilt,h.height,h.size,
    ⟨hs.1,clock.rate,clock.cont.mono sub,fun u hu => clock.pos u (sub hu),clock.initial,
      fun u hu => clock.falls _ ⟨hu.1,hu.2.trans_le hs.2⟩⟩,
    h.cap,h.weight,h.variation,pre h.parent,pre h.lapse,h.initial,h.energy,
    fun u hu => h.near u (sub hu),h.regular.through_time hs,
    ⟨D,R,pre m.core,pre m.regular,pre m.germs,pre m.background,m.top_nonneg,pre m.top⟩,
    fun u hu => h.collar u (sub hu),fun u hu => h.floor u (sub hu)⟩

def AtLevel (p : LayerPlan) (k : Cut) (b : Box) (μ : ℝ → ℝ) (ε : ℝ) (n : ℕ) (E : ℝ) :=
  ∀ s ∈ Icc b.start b.stop,
    k.RawMass b ε n (lowerScale p.N n (μ b.start) μ s) s E

theorem AtLevel.restrict {n : ℕ} {E : ℝ} (h : AtLevel p k b μ ε n E)
    (hs : s ∈ Icc b.start b.stop) : AtLevel p k (through b s hs.1) μ ε n E :=
  fun t ht => h t (Icc_subset_Icc_right hs.2 ht)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.WeightedCell.restrict
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.AtLevel.restrict
