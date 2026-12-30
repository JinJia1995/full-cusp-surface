import MHDFourCusp.EntranceCellSmooth

/-!
# The pressure strip and its spacing clock

The periodic representatives preserve the germ of J and therefore
also its first derivatives. Equality of the two minima throughout a
closed time interval gives equality of their right derivatives up to
the open right endpoint, with no uniqueness assumption for the minimum.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.PressureWord (state)
open MHD.PressureWord.Top (level)
variable {η M H K : ℝ} {B : Box}

/-- The two lifts of the development and pressure position meet
the global periodicity conditions in the pressure energy theorem. -/
structure Cell (q : ℕ) (ρ L κ M K : ℝ) (B : Box)
    (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) : Prop where
  points : B.On (AtPoint q ρ L κ M u w)
  /-- The multiplier uses the increasing pressure label. The spatial
  integrals separately use the nonnegative cutoff squared from B. -/
  strip : PressureWord.Strip B (chart u w ρ) id
  clock : TubeBounds ε ρ L K i τ B (chart u w ρ)

theorem spacing_transfer {f f' : PressureRows.Chart} (hs : PressureWord.Strip B f' id)
    (he : B.On (fun z => f'.J =ᶠ[𝓝 z] f.J)) (hb : TubeBounds ε ρ L K i τ B f) :
    TubeBounds ε ρ L K i τ B f' := by
  have hv : B.On (fun z => dJ f' z .t = dJ f z .t) := by
    intro s ht z hz
    have hg := he s ht z hz
    have hd := ((hs.smooth s ht z hz).valid.J_D db).diff
    rw [dJ,dJ,PressureEnergy.partial_eq hd,PressureEnergy.partial_eq (hd.congr_of_eventuallyEq hg.symm),
      hg.fderiv_eq (𝕜 := ℝ)]
  have h₁ : B.On (fun z => f'.J z ≤ 1) :=
    fun s ht z hz => (he s ht z hz).eq_of_nhds.trans_le (hb.upper s ht z hz)
  have h₂ : B.On (fun z => fraction i * ε ≤ -dJ f' z .t) := by
    intro s ht z hz
    rw [hv s ht z hz]
    exact hb.falls s ht z hz
  have h₃ : B.On (fun z => -dJ f' z .t ≤ (1+1/20)*(fraction i*ε)) := by
    intro s ht z hz
    rw [hv s ht z hz]
    exact hb.narrow s ht z hz
  have hm (s) (ht : s ∈ Icc B.start B.stop) : μ B f' s = μ B f s := by
    have hl : level B f' s = level B f s :=
      funext fun z => (he s ht z z.property).eq_of_nhds
    rw [μ,μ,hl]
  have hx := hm _ (left_mem_Icc.mpr B.time)
  refine ⟨h₁,h₂,h₃,hs.clock hb.clock.rate h₁ h₂,?_,?_,?_,
    ⟨hb.scale.pos,hb.scale.upper,hb.scale.speed,hx.trans_le hb.scale.entrance,hb.scale.fall⟩⟩
  · intro s ht
    rw [hm s ht]
    exact hb.minimum s ht
  · intro s ht
    obtain ⟨v,hd,hv'⟩ := hb.derivative s ht
    refine ⟨v,hd.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl),hv'⟩
    filter_upwards [Icc_mem_nhdsGE ht.2] with t ht'
    exact hm t ⟨ht.1.trans ht'.1,ht'.2⟩
  rw [hx]
  exact hb.entrance

theorem make_cell (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (ha : Reading i η M) (hr : Radius i κ H) (hc : Small i ε ρ L κ η M)
    (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B)
    (hb : TubeBounds ε ρ L K i τ B (actualChart u w ρ t)) : Cell q ρ L κ M K B u w := by
  have ht (s) (hs : s ∈ Icc B.start B.stop) : s ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    exact ⟨by linarith only [hf.start,hs.1,h.time.short],hs.2.trans_lt hf.stop⟩
  have hl (z) (hz : z ∈ Icc B.lo B.hi) : |z 0| < ρ/2 :=
    inner_label g.size.1 (abs_le.mp ((hf.labels hz).trans hd))
  have hp : B.On (AtPoint q ρ L κ M u w) := by
    intro s hs z hz
    rw [space_event]
    exact (at_label h g hg ha hr hc (ht s hs) (hl z hz) _).1
  have he : B.On (fun z => (chart u w ρ).J =ᶠ[𝓝 z] (actualChart u w ρ t).J) := by
    intro s hs z hz
    rw [space_event]
    exact spacing_germ t (ht s hs) (hl z hz) _
  obtain ⟨hu,hΦ⟩ := periods g hf
  have hs : PressureWord.Strip B (chart u w ρ) id :=
    ⟨fun s ht z hz => (hp s ht z hz).smooth,fun _ _ _ _ => contDiffAt_id,hu,hΦ⟩
  exact ⟨hp,hs,spacing_transfer hs he hb⟩

theorem bounded {E : Type} [NormedAddCommGroup E] {f : Space 2 → E}
    (h : B.On (ContinuousAt f)) : ∃ A > (0:ℝ), B.On (fun z => ‖f z‖ ≤ A) := by
  have hc : ContinuousOn (fun p : ℝ × PressureEnergy.Space => f (PressureEnergy.event p.1 p.2))
      B.slab := fun p hp => ((h p.1 hp.1 p.2 hp.2).comp (f := fun p : ℝ × PressureEnergy.Space =>
        PressureEnergy.event p.1 p.2) Box.event_cont.continuousAt).continuousWithinAt
  have hk : IsCompact B.slab := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),
    fun s ht z hz => (hA (s,z) ⟨ht,hz⟩).trans (le_max_right _ _)⟩

namespace Cell
variable (c : Cell q ρ L κ M K B u w)
include c

theorem derivative :
    ∃ A > (0:ℝ), B.On (fun z => ∀ j, ‖PressureWord.gradient (state (chart u w ρ)) z j‖ ≤ A) := by
  obtain ⟨A,hA,hb⟩ := bounded (B := B) (f := PressureWord.gradient (state (chart u w ρ)))
    (fun s ht z hz => (PressureWord.gradient_smooth (c.strip.smooth s ht z hz).packed).continuousAt)
  exact ⟨A,hA,fun s ht z hz j => (norm_le_pi_norm _ j).trans (hb s ht z hz)⟩

theorem tube_of_bounds {A E : ℝ}
    (hb : B.On (fun z => ‖state (chart u w ρ) z‖ ≤ E))
    (hd : B.On (fun z => ∀ j, ‖PressureWord.gradient (state (chart u w ρ)) z j‖ ≤ A)) :
    PressureWord.Top.Tube B (chart u w ρ) id rest κ E A (fraction i * ε) :=
  c.clock.tube c.strip (fun s ht z hz => (c.points s ht z hz).close) hb hd

theorem tube :
    ∃ E A : ℝ, 0 < E ∧ 0 < A ∧
      PressureWord.Top.Tube B (chart u w ρ) id rest κ E A (fraction i * ε) := by
  obtain ⟨E,hE,hb⟩ := bounded (B := B) (f := state (chart u w ρ))
    (fun s ht z hz => (c.strip.smooth s ht z hz).packed.continuousAt)
  obtain ⟨A,hA,hd⟩ := c.derivative
  exact ⟨E,A,hE,hA,c.tube_of_bounds hb hd⟩

theorem tube_fixed (hq : 54 ≤ q) :
    ∃ A > (0:ℝ), PressureWord.Top.Tube B (chart u w ρ) id rest κ
      (stateBound i ρ L κ M) A (fraction i * ε) := by
  obtain ⟨A,hA,hd⟩ := c.derivative
  exact ⟨A,hA,c.tube_of_bounds
    (fun s ht z hz => (c.points s ht z hz).bound hq (c.clock.upper s ht z hz)) hd⟩

end Cell

end MHDFourCusp.Terminal.EntranceCell
end
