import MHDFourCusp.PressureTraceResult
import MHDFourCusp.EntranceEstimates
import MHDFourCusp.LowerMatrixContinuation

/-!
# A continuation criterion at the four incoming pressure faces

We use a cap two entrance lengths beyond the initial face. To reach
the cap while the spacing stays uniformly positive is the continuation
input. The clock shows that no regular strip reaches this cap.
-/
set_option autoImplicit false

/-!
# Selecting the endpoint from local continuations

A positive lower bound j for the minimum at a regular time supplies a
further time depending on j but independent of the regular time.
Neither a maximal endpoint nor any limiting value is an input.
-/
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Set

variable {a T : ℝ} {S : Set ℝ} {m : ℝ → ℝ}

structure Restart (S : Set ℝ) (m : ℝ → ℝ) (a T : ℝ) : Prop where
  time : a < T
  start : a ∈ S
  pos : 0 < m a
  bounds : S ⊆ Icc a T
  previous : ∀ s ∈ S, Icc a s ⊆ S
  progress : ∀ j > (0:ℝ), ∃ r > (0:ℝ), ∀ s ∈ S, j ≤ m s → min T (s+r) ∈ S

namespace Restart
variable (h : Restart S m a T)
include h

theorem endpoint :
    ∃ t ∈ Ioc a T, Ico a t ⊆ S ∧
      ∀ j > (0:ℝ), (∀ s ∈ Ico a t, j ≤ m s) → T ≤ t := by
  have ne : S.Nonempty := ⟨a,h.start⟩
  have bd : ∀ s ∈ S, s ≤ T := fun _ hs => (h.bounds hs).2
  have hb : BddAbove S := ⟨T,bd⟩
  have h₁ : a < sSup S := by
    obtain ⟨r,hr,hs⟩ := h.progress _ h.pos
    exact (lt_min h.time (lt_add_of_pos_right _ hr)).trans_le
      (le_csSup hb (hs a h.start le_rfl))
  have hp : Ico a (sSup S) ⊆ S := by
    intro s hs
    obtain ⟨v,hv,hv'⟩ := exists_lt_of_lt_csSup ne hs.2
    exact h.previous v hv ⟨hs.1,hv'.le⟩
  refine ⟨sSup S,⟨h₁,csSup_le ne bd⟩,hp,?_⟩
  intro j hj hl
  obtain ⟨r,hr,hs⟩ := h.progress j hj
  obtain ⟨s,hs₁,hs₂⟩ := exists_between (max_lt h₁ (sub_lt_self (sSup S) hr))
  have ha : s ∈ Ico a (sSup S) := ⟨(max_lt_iff.mp hs₁).1.le,hs₂⟩
  have hc := le_csSup hb (hs s (hp ha) (hl s ha))
  exact (min_le_iff.mp hc).resolve_right (not_le.mpr (sub_lt_iff_lt_add.mp
    (max_lt_iff.mp hs₁).2))

end Restart
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end

noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}
open MHD.PressureWord.Hierarchy (energy augmented direct sliceSup damping)
open MHD.PressureWord.Closing (Constants)
open MHD.PressureEnergy (event)
open MHD.PressureWord.Top (μ)
variable {n n₀ : ℕ} {A₀ G₀ Y₀ Z₀ E I X Y Z O J S₀ : ℝ}

open TerminalTrace (Until Realized Forms NoGap)
open MHD.PressureWord.Top (level)
variable {b : Box} {f g₁ : PressureRows.Chart} {j σ : ℝ}

structure LastStrip (i : Family) (ε κ Y : ℝ) (P : FullBoundary.Problem 2 State)
    (B : Box) (f : PressureRows.Chart) (b : Box) (g : PressureRows.Chart) : Prop where
  agrees : MatchesFace B f b g
  position : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] f.Φ
  branch_eq : g.e = branch i ε
  regular : Until b g (fraction i * ε) Y
  development : TerminalTrace.Realized P b g
  region : ∃ R, ∀ s ∈ Ico b.start b.stop, ∀ z : Top.Cell b,
    state g (event s z) ∈ rangeSet κ R
  geometry : ∃ σ j, TerminalTrace.Geometry b g σ j
  restart : ∀ j > (0:ℝ), (∀ s ∈ Ico b.start b.stop, j ≤ μ b g s) →
    2*ε^50 ≤ b.stop-b.start

theorem MatchesFace.initialMinimum (h : MatchesFace B f b g₁) (hs : Strip B f id)
    (w : Until b g₁ σ Y) :
    μ b g₁ b.start = μ B f B.start := by
  have eq (z) (hz : z ∈ Icc B.lo B.hi) :
      g₁.J (event b.start z) = f.J (event B.start z) := by
    rw [h.time]
    exact congrArg (fun Q' : Q => Q'.2.1.1) (h.state_germ z hz).eq_of_nhds
  have ha := w.spacing.minimum b.start ⟨le_rfl,w.before⟩
  have hb := hs.minimum (left_mem_Icc.mpr B.time)
  obtain ⟨z,hz⟩ := ha.1
  obtain ⟨y,hy⟩ := hb.1
  refine le_antisymm (ha.2 ⟨⟨y.val,h.cell.symm ▸ y.property⟩,
    (eq y.val y.property).trans hy⟩) ?_
  have hi : z.val ∈ Icc B.lo B.hi := h.cell ▸ z.property
  exact hb.2 ⟨⟨z.val,hi⟩,(eq z.val hi).symm.trans hz⟩

namespace LastStrip
variable {P₁ : FullBoundary.Problem 2 State} {u₁ : Development P₁}
  (p : LastStrip i ε κ Y P₁ B f b g₁)
include p

theorem duration (he : 0 < ε) (hs : Strip B f id)
    (hu : μ B f B.start ≤ (51/50)*i.k*ε^51) :
    b.stop-b.start ≤ (51/49)*ε^50 := by
  obtain ⟨F,V,h⟩ := p.regular.face
  obtain ⟨z,hz⟩ := (p.regular.spacing.minimum b.start ⟨le_rfl,p.regular.before⟩).1
  have hb : fraction i * ε * (b.stop-b.start) ≤ μ B f B.start :=
    (le_add_of_nonneg_left (h.nonneg z)).trans
      ((h.strip _ ⟨le_rfl,p.regular.before⟩ z).1.trans_eq
        (hz.trans (p.agrees.initialMinimum hs p.regular)))
  apply le_of_mul_le_mul_left _ (mul_pos (fraction_pos i) he)
  exact (hb.trans hu).trans_eq (by unfold fraction; ring)

theorem formation (he : 0 < ε) (hr : LowRadius i κ H) (hd : Greatest u₁)
    (hs : Strip B f id) (hu : μ B f B.start ≤ (51/50)*i.k*ε^51) :
    TerminalTrace.Forms u₁ b g₁ (fraction i * ε) Y := by
  obtain ⟨R,hR⟩ := p.region
  obtain ⟨σ,j,hg⟩ := p.geometry
  have hr' := (hr.toRadius.region he R).1
  rw [← p.branch_eq] at hr'
  apply p.regular.forms hg hr' hR p.development hd
  rintro ⟨l,hl,hb⟩
  linarith only [p.restart l hl hb,p.duration he hs hu,pow_pos he 50]

end LastStrip

/-!
# Obtaining the last strip from regular times

The clock used by the local restart property is the actual minimum
on the period cell. A continuation is required to agree with both
the position and the state near the incoming slice. No terminal
time, zero label or singular boundary is prescribed.
-/

open TerminalTrace (through Restart)
variable {P₁ : FullBoundary.Problem 2 State}

structure Restartable (i : Family) (ε κ Y : ℝ) (P : FullBoundary.Problem 2 State)
    (B : Box) (f g : PressureRows.Chart) : Prop where
  initial : 0 < B.start
  agrees : MatchesFace B f B g
  position : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] f.Φ
  branch_eq : g.e = branch i ε
  estimates : ∃ (S : Set ℝ) (R σ j : ℝ), 0 < σ ∧ 0 < j ∧
    Restart S (μ B g) B.start (B.start + 2*ε^50) ∧
    ∀ s ∈ S, ∀ h : B.start ≤ s,
      TerminalTrace.Controlled (through B s h) g (fraction i * ε) Y ∧
      ∀ z : Top.Cell B, state g (event s z) ∈ rangeSet κ R ∧
        σ ≤ Hierarchy.curvature g (event s z) ∧
        (z.val 0 = B.lo 0 ∨ z.val 0 = B.hi 0 → j ≤ Top.level B g s z) ∧
        ∃ d : Development P, g.graph (event s z) ∈ d.dom ∧
          g.u =ᶠ[𝓝 (g.graph (event s z))] d.sol

theorem Restartable.last (p : Restartable i ε κ Y P₁ B f g₁) :
    ∃ b, LastStrip i ε κ Y P₁ B f b g₁ := by
  obtain ⟨S,R,σ,j,hσ,hj,h,hs⟩ := p.estimates
  obtain ⟨v,hv,hv',hh⟩ := h.endpoint
  let b := through B v hv.1.le
  refine ⟨b,⟨rfl,rfl,p.agrees.state_germ⟩,p.position,p.branch_eq,⟨hv.1,?_⟩,
    ⟨p.initial,?_⟩,⟨R,?_⟩,⟨σ,j,hσ,hj,?_,?_⟩,?_⟩
  · intro s ht
    exact (hs s (hv' ht) ht.1).1
  · intro s ht z
    exact ((hs s (hv' ht) ht.1).2 z).2.2.2
  · intro s ht z
    exact ((hs s (hv' ht) ht.1).2 z).1
  · intro s ht z
    exact ((hs s (hv' ht) ht.1).2 z).2.1
  · intro s ht z
    exact ((hs s (hv' ht) ht.1).2 z).2.2.1
  · intro m hm hl
    exact le_sub_iff_add_le'.mpr (hh m hm hl)


end MHDFourCusp.Terminal.EntranceCell
end
