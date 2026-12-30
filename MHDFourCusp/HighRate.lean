import MHDFourCusp.HighIncomingFace
import MHDFourCusp.HighRateScaled
import MHDFourCusp.SmallMassFace

/-!
# Compression of every matching regular extension

The initial rate error and the upper bound on the initial minimum
come from the incoming cell. A matching chart inherits both by
agreement of germs. On the extension we require the regular strip,
collar estimates and a direct energy bound. The rate bounds and
the upper bound for the duration follow from these hypotheses.
In particular we impose no rate condition at positive times.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Filter Set Topology
open MHD MHD.Pressure Regional
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem bottom top)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord
open MHD.PressureWord.Top (Tube μ)
open MHD.PressureWord.TerminalTrace (through)

variable {ε R ρ L δ κ K M : ℝ} {q : ℕ} {C τ a x : Family → ℝ}
  {U : PlaneRays.Profile} {i : Family}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {B b : Box} {f g : PressureRows.Chart}

theorem matched_sides (hm : MatchesFace B f b g) : b.lo = B.lo ∧ b.hi = B.hi := by
  have hl : b.lo ∈ Icc B.lo B.hi := hm.cell ▸ left_mem_Icc.mpr b.sides
  have hr : b.hi ∈ Icc B.lo B.hi := hm.cell ▸ right_mem_Icc.mpr b.sides
  have hl' : B.lo ∈ Icc b.lo b.hi := hm.cell.symm ▸ left_mem_Icc.mpr B.sides
  have hr' : B.hi ∈ Icc b.lo b.hi := hm.cell.symm ▸ right_mem_Icc.mpr B.sides
  exact ⟨le_antisymm hl'.1 hl.1,le_antisymm hr.2 hr'.2⟩

theorem ReadyFace.transfer (h : ReadyFace i B f δ ε K) (hm : MatchesFace B f b g) :
    ReadyFace i b g δ ε K :=
  ⟨h.toInitialRate.transfer hm,(matched_sides hm).1.trans h.left,(matched_sides hm).2.trans h.right,
    hm.minimum_eq.trans_le h.low⟩

theorem matching_prefixes (i : Family) (δ : ℝ) (hd : 0 < δ) (K A M : ℝ) :
    ∃ Y > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {B b : Box} {f g : PressureRows.Chart} {v : ℝ → ℝ} {n : ℕ},
      ReadyFace i B f δ ε K → MatchesFace B f b g → 16 ≤ n → Strip b g v →
      (∀ t, ∀ ht : t ∈ Icc b.start b.stop, t-b.start ≤ 2*ε^50 →
        (∃ r R D, Tube (through b t ht.1) g v rest r R D (fraction i*ε)) →
        Scaled (through b t ht.1) g n A M ε) →
      b.stop-b.start < (51/49)*ε^50 ∧ Result i b g v ε Y := by
  obtain ⟨Y,hY,hh⟩ := scaled_prefixes i δ hd K A M
  refine ⟨Y,hY,?_⟩
  filter_upwards [hh] with ε h
  intro B b f g v n hf hm hn hs hbound
  have ha := hf.transfer hm
  have hb := h ha.left ha.right hn hs ha.toInitialRate (Or.inr ha.low) hbound
  obtain ⟨_,_,_,hT⟩ := hb.tube
  exact ⟨duration hT ha.low,hb⟩

theorem matching (i : Family) (δ : ℝ) (hd : 0 < δ) (K A M : ℝ) :
    ∃ Y > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {B b : Box} {f g : PressureRows.Chart} {v : ℝ → ℝ} {n : ℕ},
      ReadyFace i B f δ ε K → MatchesFace B f b g → 16 ≤ n → Strip b g v →
      (∀ s ∈ Icc b.start b.stop, Sobolev.Collar b g n A s) →
      (∀ s ∈ Icc b.start b.stop, ε^2 * Hierarchy.direct b g n s ≤ M) →
      b.stop-b.start < (51/49)*ε^50 ∧ Result i b g v ε Y := by
  obtain ⟨Y,hY,hh⟩ := matching_prefixes i δ hd K A M
  refine ⟨Y,hY,?_⟩
  filter_upwards [hh] with ε h
  intro B b f g v n hf hm hn hs ha hM
  exact h hf hm hn hs (fun _ hS _ _ => Scaled.prefix ⟨ha,hM⟩ hS)

end MHDFourCusp.Terminal.EntranceCell.Compression
end
