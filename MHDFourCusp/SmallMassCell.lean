import MHDFourCusp.SmallMassChoice
import MHDFourCusp.SmallMassFace
import MHDFourCusp.HighCauchy

/-!
# A single mass comparison for an incoming cell and its extensions

The bound W on the original weighted squares comes from the Cauchy
estimates. A change of normal multiplier costs a fixed comparison
constant. On any matching regular prefix the same bound applies at
the initial face. The cutoff and spatial period cell must be preserved.
The bound at later times on a prefix still requires propagation.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open SmallCoefficient (Low)
open LowerMatrix (normalized)
open Cusp.Equivalence (Compare)

variable {i : Family} {κ H E J ε D c₀ : ℝ} {b : Box} {q : PressureRows.Chart} {cut : ℝ → ℝ}

open ClockVariation (fraction)
open MHD.CartesianEnergy (perturbedProblem)
open FullBoundary (Development)

/-- The constant is fixed on the normalized range of radius R.
The derivative bound and the multiplier may vary with the amplitude. -/
structure MassControl (i : Family) (κ R C : ℝ) : Prop where
  one : 1 ≤ C
  compare : ∀ {b : Box} {q : PressureRows.Chart} {cut : ℝ → ℝ}
      {ν δ c L E D c₀ ε : ℝ}, 0 < ε → ε ≤ 1 → q.e = branch i ε →
      Top.Tube b q cut rest κ E D c₀ → Bounds b q cut ν δ c L →
      b.On (fun z => normalized ε (state q z) ∈ rangeSet κ R) →
      ∀ N t, t ∈ Icc b.start b.stop →
      Compare C (Hierarchy.energy b q cut ν N t) (SmallDensity.direct ε b q N t)

theorem Radius.mass_control (hr : Radius i κ H) (R : ℝ) :
    ∃ C, MassControl i κ R C := by
  obtain ⟨C,hC,hcmp⟩ := hr.compare_normalized R
  refine ⟨C,hC,?_⟩
  intro b q cut ν δ c L E D c₀ ε he hu hf h a hk n t ht
  exact (hcmp he hu hf h a hk n t ht).1

variable {R C W : ℝ} {n : ℕ} {t : ℝ} {ν δ c L : ℝ}

theorem enlarge_range {z : Q} (h : z ∈ rangeSet κ E) (hle : E ≤ R) : z ∈ rangeSet κ R :=
  ⟨Metric.closedBall_subset_closedBall hle h.1,h.2⟩

namespace MassControl
variable (p : MassControl i κ R C)
include p

theorem price (he : 0 < ε) (hu : ε ≤ 1) (hf : q.e = branch i ε)
    (h : Top.Tube b q cut rest κ E D c₀) (a : Bounds b q cut ν δ c L)
    (hk : b.On (fun z => normalized ε (state q z) ∈ rangeSet κ R))
    (ht : t ∈ Icc b.start b.stop) (hb : Hierarchy.direct b q n t ≤ W) :
    Hierarchy.energy b q cut ν n t ≤ C * W :=
  (p.compare he hu hf h a hk n t ht).forward.trans (mul_le_mul_of_nonneg_left
    ((SmallDensity.direct_bounds h he hu n ht).1.trans hb) (zero_le_one.trans p.one))

theorem recovery (he : 0 < ε) (hu : ε ≤ 1) (hf : q.e = branch i ε)
    (h : Top.Tube b q cut rest κ E D c₀) (a : Bounds b q cut ν δ c L)
    (hk : b.On (fun z => normalized ε (state q z) ∈ rangeSet κ R))
    (n : ℕ) (ht : t ∈ Icc b.start b.stop) :
    ε^2 * Hierarchy.direct b q n t ≤ C * Hierarchy.energy b q cut ν n t :=
  (SmallDensity.direct_bounds h he hu n ht).2.trans (p.compare he hu hf h a hk n t ht).reverse

theorem transfer {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {E₀ D₀ σ : ℝ}
    (he : 0 < ε) (hu : ε ≤ 1) (hf : f.e = branch i ε)
    (h₀ : Top.Tube B f v rest κ E₀ D₀ σ)
    (hW : Hierarchy.direct B f n B.start ≤ W)
    (hn : 0 < n) (hq : q.e = branch i ε) (hm : MatchesFace B f b q)
    (hχ : b.χ = B.χ) (h : Top.Tube b q cut rest κ E D c₀)
    (a : Bounds b q cut ν δ c L)
    (hk : b.On (fun z => normalized ε (state q z) ∈ rangeSet κ R)) :
    Hierarchy.energy b q cut ν n b.start ≤ C * W := by
  have hs := left_mem_Icc.mpr b.time
  have hi := left_mem_Icc.mpr B.time
  refine (p.compare he hu hq h a hk n b.start hs).forward.trans
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans p.one))
  rw [hm.direct_eq h₀.smooth h.smooth (hq.trans hf.symm) hχ hn]
  exact (SmallDensity.direct_bounds h₀ he hu n hi).1.trans hW

end MassControl

/-- The incoming normalized radius is at most the larger of the
ordinary state bound and J. For a regular prefix the state bound
may increase by one and the normal matrix estimate uses one more. -/
def massRadius (i : Family) (ρ L κ M J : ℝ) :=
  max (stateBound i ρ L κ M + 1 + 1) J

variable {τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {ρ M K V G Y Z Λ A X : ℝ} {m n₀ : ℕ} {B : Box}

namespace HighCell
variable (h : HighCell n m ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w)
  (p : MassControl i κ (massRadius i ρ L κ M J) C)
  (hu : ε ≤ 1)
include h p hu

theorem weighted_bound {ω : ℝ → ℝ} {l : ℝ}
    (ht : Top.Tube B (chart u w ρ) ω rest κ E D c₀)
    (ha : Bounds B (chart u w ρ) ω ν l c G) (hs : t ∈ Icc B.start B.stop) :
    Hierarchy.energy B (chart u w ρ) ω ν n t ≤ C * W := by
  have he := h.clock.scale.pos
  have hk := normalized_range he hu h.energy.top h.jet
  refine p.price he hu rfl ht ha ?_ hs (h.direct _ hs)
  intro s hs z hz
  exact enlarge_range (hk s hs z hz)
    (max_le_max (by linarith only) le_rfl)

theorem mass (hs : t ∈ Icc B.start B.stop) :
    Hierarchy.energy B (chart u w ρ) id (test δ) n t ≤ C * W :=
  h.weighted_bound p hu h.energy.top h.energy.low hs

theorem multiplier {ω : ℝ → ℝ} {l : ℝ} (hω : LowerMatrix.Profile ω l)
    (hν : 0 ≤ ν) (hl : ν*l ≤ 1/48) (hs : t ∈ Icc B.start B.stop) :
    Hierarchy.energy B (chart u w ρ) ω ν n t ≤ C * W :=
  h.weighted_bound p hu (LowerMatrix.swap_tube h.energy.top hω)
    (LowerMatrix.swap_bounds h.energy.low hν hl hω) hs

theorem plan_energy (d : LocalPlan i ε ρ δ L κ M V G Y Z A n (Λ*ε))
    {ω : ℝ → ℝ} (hω : LowerMatrix.Profile ω d.width)
    (hs : t ∈ Icc B.start B.stop) :
    Hierarchy.energy B (chart u w ρ) ω d.height n t ≤ C * W :=
  h.multiplier p hu hω (div_pos d.design.strength h.clock.scale.pos).le
    (d.design.scale_small h.clock.scale.pos hu) hs

/-- The same W controls the initial energy on a matching regular
prefix. At positive times the returned norm is bounded by C times
the running energy after multiplication by ε². -/
theorem prefix_mass {D₂ A₀ Λ₀ : ℝ} {v : ℝ → ℝ} {f : PressureRows.Chart}
    {k : PrefixCosts i κ (stateBound i ρ L κ M + 1) D D₂ A₀ Λ₀}
    (hn : 0 < n) (hf : f.e = branch i ε) (hm : MatchesFace B (chart u w ρ) b f)
    (hχ : b.χ = B.χ) (ha : k.Ready v b f ε (fraction i)) :
    Hierarchy.energy b f v (k.ν₀/ε) n b.start ≤ C * W ∧
    ∀ s ∈ Icc b.start b.stop, ε^2 * Hierarchy.direct b f n s ≤
      C * Hierarchy.energy b f v (k.ν₀/ε) n s := by
  have he := h.clock.scale.pos
  have hk : b.On (fun z => normalized ε (state f z) ∈
      rangeSet κ (massRadius i ρ L κ M J)) := fun s hs z hz =>
    enlarge_range (ha.normalized s hs z hz).2.1 (le_max_left _ _)
  exact ⟨p.transfer he hu rfl h.energy.top (h.direct _ (left_mem_Icc.mpr B.time))
    hn hf hm hχ ha.tube ha.bounds hk,
    fun _ hs => p.recovery he hu hf ha.tube ha.bounds hk n hs⟩

end HighCell

namespace OrderChoice.Setup

theorem mass_controls (p : OrderChoice.Setup) :
    ∃ C : Family → ℝ, ∀ i, MassControl i (p.κ i)
      (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i) := by
  choose C hC using fun i => (p.spectral i).toRadius.mass_control
    (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J)
  exact ⟨C,hC⟩

/-- Both the differentiation threshold and the comparison constants
are fixed before the order of the estimate or the amplitude is chosen. -/
theorem mass_from_data : ∃ (p : OrderChoice.Setup) (C : Family → ℝ),
    (∀ i, MassControl i (p.κ i) (massRadius i p.ρ p.L (p.κ i) (p.M i) p.J) (C i)) ∧
    p.all_orders := by
  obtain ⟨p,hp⟩ := high_from_data
  obtain ⟨cost,hc⟩ := p.mass_controls
  exact ⟨p,cost,hc,hp⟩

end OrderChoice.Setup

end MHDFourCusp.Terminal.EntranceCell
end
