import MHDFourCusp.HighRateData
import MHDFourCusp.HighAbsorb
import MHDFourCusp.HighReserveFace

/-!
# Replacing the direct derivative test by the running energy

The multiplier and the constants in its bounds may vary with the
trial prefix. The collar cost and the energy ceiling are common.
No compact range for the extension is part of the test.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Filter Set Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord.TerminalTrace (through)
open ClockVariation
open OrderChoice (Setup)

variable {P₁ : FullBoundary.Problem 2 State} {i : Family} {B : Box} {f g : PressureRows.Chart}
  {δ ε κ R C A M Y : ℝ} {n : ℕ}

def EnergyTest (P₁ : FullBoundary.Problem 2 State) (B : Box) (g : PressureRows.Chart)
    (i : Family) (ε A M : ℝ) (n : ℕ) : Prop :=
  ∀ s, ∀ hs : B.start ≤ s, s ∈ physicalPrefixes P₁ B g → s-B.start ≤ 2*ε^50 →
    (∃ r R D, Tube (through B s hs) g id rest r R D (fraction i*ε)) →
    ∃ v ν l c L, (through B s hs).On (fun x => ContDiffAt ℝ 1 v (x (some 0))) ∧
      Bounds (through B s hs) g v ν l c L ∧
      ∀ t ∈ Icc B.start s,
        Sobolev.Collar B g n A t ∧ Hierarchy.energy B g v ν n t ≤ M

theorem EnergyTest.slices (h : EnergyTest P₁ B g i ε A M n) (he : 0 < ε) (hu : ε ≤ 1)
    (hn : 16 ≤ n) (h₁ : B.lo = CartesianEnergy.bottom δ) (h₂ : B.hi = CartesianEnergy.top δ)
    (hm : MatchesFace B f B g) (hb : g.e = branch i ε) (hr : Reserve B f ε κ R)
    (mc : MassControl i κ R C) (hB : Bridge i δ A C M Y ε) :
    SliceTest P₁ B g i ε A (C*M) n := by
  intro s hs hp hl hT
  obtain ⟨v,ν,l,c,L,hv,hd,ha⟩ := h s hs hp hl hT
  obtain ⟨r,E,D,hT⟩ := hT
  have hT' : Tube (through B s hs) g v rest r E D (fraction i*ε) :=
    ⟨⟨hT.smooth,hv,hT.solution,hT.coordinate⟩,
      hT.rate,hT.close,hT.bounded,hT.derivative,hT.upper,hT.falls,hT.narrow⟩
  have a : Running (through B s hs) g v δ A M ν l c L ε n :=
    ⟨h₁,h₂,hn,hl,hd,fun t ht => (ha t ht).1,fun t ht => (ha t ht).2⟩
  have h₀ : Reserve (through B s hs) g ε κ R := hr.transfer ⟨hm.time,hm.cell,hm.state_germ⟩
  exact ⟨(ha s (right_mem_Icc.mpr hs)).1,
    hB.recover he hu hb mc a hT' h₀ s (right_mem_Icc.mpr hs)⟩

structure EnergyExtension (P₁ : FullBoundary.Problem 2 State) (B : Box) (f g : PressureRows.Chart)
    (i : Family) (ε A M : ℝ) (n : ℕ) : Prop where
  matches_face : MatchesFace B f B g
  position : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] f.Φ
  branch_eq : g.e = branch i ε
  test : EnergyTest P₁ B g i ε A M n
  progress : Progress P₁ B g ε

open LowerMatrix (normalized)

structure EnergyResult (i : Family) (B : Box) (f : PressureRows.Chart) (v : ℝ → ℝ)
    (ε Y κ R C A M : ℝ) (n : ℕ) : Prop extends Result i B f v ε Y where
  duration : B.stop-B.start < (51/49)*ε^50
  compact : B.On (fun z => normalized ε (state f z) ∈ rangeSet κ R)
  scaled : Scaled B f n A (C*M) ε

/-- All costs are fixed before the choice of the regular extension.
The multiplier parameters may be selected independently on each
trial prefix. Their bounds and the energy are only used while the
weak rate inequalities are true. -/
theorem energy_prefixes (i : Family) (δ : ℝ) (hd : 0 < δ) (K A C M : ℝ) :
    ∃ Y > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {B b : Box} {f g : PressureRows.Chart} {v : ℝ → ℝ} {n : ℕ} {κ R : ℝ},
      ReadyFace i B f δ ε K → Reserve B f ε κ R → MassControl i κ R C →
      MatchesFace B f b g → g.e = branch i ε → 16 ≤ n → Strip b g v →
      (∀ t, ∀ ht : t ∈ Icc b.start b.stop, t-b.start ≤ 2*ε^50 →
        (∃ r E D, Tube (through b t ht.1) g v rest r E D (fraction i*ε)) →
        ∃ ν l c L, Running (through b t ht.1) g v δ A M ν l c L ε n) →
      EnergyResult i b g v ε Y κ R C A M n := by
  obtain ⟨Y,hY,hh⟩ := matching_prefixes i δ hd K A (C*M)
  obtain ⟨Z,_,hb⟩ := bridge i δ A C M hd
  refine ⟨Y,hY,?_⟩
  filter_upwards [hh,hb,Ioc_mem_nhdsGT zero_lt_one] with ε h hB he
  intro B b f g v n κ R hf h₀ mc hm hg hn hs ha
  have hr := h₀.transfer hm
  have bounds (t) (ht : t ∈ Icc b.start b.stop) (hl : t-b.start ≤ 2*ε^50)
      (hT : ∃ r E D, Tube (through b t ht.1) g v rest r E D (fraction i*ε)) :
      Scaled (through b t ht.1) g n A (C*M) ε := by
    obtain ⟨_,_,_,_,a⟩ := ha t ht hl hT
    obtain ⟨_,_,_,tube⟩ := hT
    exact ⟨a.collar,hB.recover he.1 he.2 hg mc a tube (fun z hz => hr z hz)⟩
  obtain ⟨hl,hg'⟩ := h hf hm hn hs bounds
  have ht := right_mem_Icc.mpr b.time
  have hl' : b.stop-b.start ≤ 2*ε^50 :=
    hl.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos he.1 _).le)
  obtain ⟨_,_,_,_,a⟩ := ha b.stop ht hl' hg'.tube
  obtain ⟨_,_,_,tube⟩ := hg'.tube
  exact ⟨hg',hl,hB.absorb he.1 he.2 hg mc a tube hr,bounds b.stop ht hl' hg'.tube⟩

/-- On a full regular strip one may instead impose the coefficient,
collar and running energy bounds throughout. Neither the duration nor
the rate at a later time is assumed. -/
theorem energy_interval (i : Family) (δ : ℝ) (hd : 0 < δ) (K A C M : ℝ) :
    ∃ Y > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {B b : Box} {f g : PressureRows.Chart} {v : ℝ → ℝ} {n : ℕ} {κ R ν l c L : ℝ},
      ReadyFace i B f δ ε K → Reserve B f ε κ R → MassControl i κ R C →
      MatchesFace B f b g → g.e = branch i ε → 16 ≤ n → Strip b g v →
      Bounds b g v ν l c L →
      (∀ s ∈ Icc b.start b.stop, Sobolev.Collar b g n A s) →
      (∀ s ∈ Icc b.start b.stop, Hierarchy.energy b g v ν n s ≤ M) →
      EnergyResult i b g v ε Y κ R C A M n := by
  obtain ⟨Y,hY,hh⟩ := energy_prefixes i δ hd K A C M
  refine ⟨Y,hY,?_⟩
  filter_upwards [hh] with ε h
  intro B b f g v n κ R ν l c L hf h₀ mc hm hg hn hs hd' ha he
  apply h hf h₀ mc hm hg hn hs
  intro t ht hl _
  have h₁ := hf.transfer hm
  exact ⟨ν,l,c,L,h₁.left,h₁.right,hn,hl,Restriction.bounds hd' ht,Restriction.collar ha ht,
    fun s hs => he s ⟨hs.1,hs.2.trans ht.2⟩⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
