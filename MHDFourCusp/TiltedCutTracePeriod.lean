import MHDFourCusp.TiltedBufferedPhysicalCut
import Mathlib.Algebra.Field.Periodic

/-! Periodic extension takes place after recovering the Cartesian
trace derivatives. It does not require a periodic choice of pressure
inverse chart or a second energy integral outside the fixed cell. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullBoundary Set Filter
open scoped ContDiff Topology

def cutTrace (u : Divergence.Field) (R : Space → ℝ) : Space → State :=
  u ∘ graphEvent R

def CutTraceBound (u : Divergence.Field) (R : Space → ℝ) (C : ℝ) (x : Space) : Prop :=
  ContDiffAt ℝ ∞ (cutTrace u R) x ∧
    ∀ β : List (Fin 3), β.length ≤ 6 →
      ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) β (cutTrace u R) x‖ ≤ C

theorem graphEvent_periodic_shift {R : Space → ℝ} (hR : HeightPeriods R)
    (x : Space) (i : Fin 2) :
    graphEvent R (x+(2*Real.pi) • (Pi.single i.succ 1 : Space)) =
      graphEvent R x+(2*Real.pi) • Cartesian.e (some i.succ) := by
  unfold graphEvent
  rw [hR i x]
  simp only [event,map_add,map_smul,Cartesian.spatial_single,add_assoc]

theorem graphEvent_nhds_shift {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum)) {R : Space → ℝ}
    (hR : Continuous R) (hPer : HeightPeriods R)
    (x : Space) (hx : graphEvent R x ∈ u.dom) (hpos : 0 < R x) (i : Fin 2) :
    (fun y => cutTrace u.sol R (y+(2*Real.pi) • (Pi.single i.succ 1 : Space))) =ᶠ[𝓝 x]
      cutTrace u.sol R := by
  have hc : Continuous (graphEvent R) :=
    ((hR.smul continuous_const).add (Cartesian.spatial 2).continuous)
  have hn := (hc.continuousAt (x := x)).tendsto.eventually
    (u.nhds_of_pos hx (by simpa only [graphEvent,clock_event] using hpos))
  filter_upwards [hn] with y hy
  change u.sol (graphEvent R (y+(2*Real.pi) • (Pi.single i.succ 1 : Space))) =
    u.sol (graphEvent R y)
  rw [graphEvent_periodic_shift hPer]
  exact u.shift i (graphEvent R y) hy

private theorem cutTraceBound_translate {f : Space → State} {x d : Space}
    {C : ℝ} {u : Divergence.Field} {R : Space → ℝ}
    (hf : f = cutTrace u R) (h : (fun y => f (y+d)) =ᶠ[𝓝 x] f) :
    CutTraceBound u R C (x+d) ↔ CutTraceBound u R C x := by
  subst f
  let f := cutTrace u R
  have hS : ContDiffAt ℝ ∞ f (x+d) ↔ ContDiffAt ℝ ∞ f x := by
    constructor
    · intro hs
      have hc : ContDiffAt ℝ ∞ (fun y : Space => y+d) x := contDiffAt_id.add contDiffAt_const
      have ht : ContDiffAt ℝ ∞ (fun y => f (y+d)) x := ContDiffAt.comp (g := f) (f := fun y : Space => y+d) x hs hc
      exact ht.congr_of_eventuallyEq h.symm
    · intro hs
      have ht : ContDiffAt ℝ ∞ (fun y => f (y+d)) (x+d-d) := by
        simpa only [add_sub_cancel_right] using hs.congr_of_eventuallyEq h
      simpa only [Function.comp_def,sub_add_cancel] using
        ht.comp (x+d) (contDiffAt_id.sub contDiffAt_const)
  have hJ (β : List (Fin 3)) :
      Chain.mixed (fun j => (Pi.single j 1 : Space)) β f (x+d) =
        Chain.mixed (fun j => (Pi.single j 1 : Space)) β f x :=
    (congrFun (StripNorm.mixed_translate (fun j => (Pi.single j 1 : Space)) β f d) x).symm.trans
      (Germ.mixed_eventuallyEq _ β h).self_of_nhds
  let es := fun j : Fin 3 => (Pi.single j 1 : Space)
  change (ContDiffAt ℝ ∞ f (x+d) ∧ ∀ β : List (Fin 3), β.length ≤ 6 →
    ‖Chain.mixed es β f (x+d)‖ ≤ C) ↔
    (ContDiffAt ℝ ∞ f x ∧ ∀ β : List (Fin 3), β.length ≤ 6 →
    ‖Chain.mixed es β f x‖ ≤ C)
  exact and_congr hS (by simp only [es,hJ])

/-- Once actual coverage and trace bounds have been checked on a
single positive transverse cell, both extend to the whole cut in
the same physical development. -/
theorem tilted_cut_trace_periodic {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum)) {R : Space → ℝ}
    (hR : Continuous R) (hPer : HeightPeriods R) (hpos : ∀ x, 0 < R x)
    (ρ C X : ℝ)
    (hCell : ∀ y : FullAtlas.Y 2, (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
      let x := normalPoint X y
      graphEvent R x ∈ u.dom ∧ u.sol (graphEvent R x) ∈ Metric.closedBall rest ρ ∧
      CutTraceBound u.sol R C x) :
    ∀ y : FullAtlas.Y 2,
      let x := normalPoint X y
      graphEvent R x ∈ u.dom ∧ u.sol (graphEvent R x) ∈ Metric.closedBall rest ρ ∧
      CutTraceBound u.sol R C x := by
  let Q := fun x : Space => graphEvent R x ∈ u.dom ∧
    u.sol (graphEvent R x) ∈ Metric.closedBall rest ρ ∧ CutTraceBound u.sol R C x
  have hper (i : Fin 2) :
      Function.Periodic Q ((2*Real.pi) • (Pi.single i.succ 1 : Space)) := by
    intro x
    let d := (2*Real.pi) • (Pi.single i.succ 1 : Space)
    change Q (x+d) = Q x
    have hG := graphEvent_periodic_shift hPer x i
    have hd : graphEvent R (x+d) ∈ u.dom ↔ graphEvent R x ∈ u.dom := by
      rw [hG]
      exact u.periodic i _
    have sh (hx : graphEvent R x ∈ u.dom) :
        CutTraceBound u.sol R C (x+d) ↔ CutTraceBound u.sol R C x :=
      cutTraceBound_translate rfl (graphEvent_nhds_shift u hR hPer x hx (hpos x) i)
    have hs (hx : graphEvent R x ∈ u.dom) :
        u.sol (graphEvent R (x+d)) = u.sol (graphEvent R x) := by
      rw [hG]
      exact u.shift i _ hx
    apply propext
    change (graphEvent R (x+d) ∈ u.dom ∧ _ ∧ _) ↔ (graphEvent R x ∈ u.dom ∧ _ ∧ _)
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨hd.mp h1,(hs (hd.mp h1)) ▸ h2,(sh (hd.mp h1)).mp h3⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨hd.mpr h1,(hs h1).symm ▸ h2,(sh h1).mpr h3⟩
  let pair : ℝ → ℝ → FullAtlas.Y 2 := fun a b => Fin.cases a (fun _ => b)
  let p : ℝ := 2*Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  have sx₀ (a b : ℝ) : normalPoint X (pair (a+p) b) =
      normalPoint X (pair a b)+p • (Pi.single (0 : Fin 2).succ 1 : Space) := by
    funext j
    fin_cases j <;> simp [normalPoint,pair,Pi.single_apply] <;> rfl
  have sx₁ (a b : ℝ) : normalPoint X (pair a (b+p)) =
      normalPoint X (pair a b)+p • (Pi.single (1 : Fin 2).succ 1 : Space) := by
    funext j
    fin_cases j <;> simp [normalPoint,pair,Pi.single_apply] <;> rfl
  intro y
  have h₁ : Function.Periodic (fun a => Q (normalPoint X (pair a (y 1)))) p :=
    fun a => (congrArg Q (sx₀ a (y 1))).trans (hper 0 _)
  obtain ⟨a,ha,ha'⟩ := h₁.exists_mem_Ico₀ hp (y 0)
  have h₂ : Function.Periodic (fun b => Q (normalPoint X (pair a b))) p :=
    fun b => (congrArg Q (sx₁ a b)).trans (hper 1 _)
  obtain ⟨b,hb,hb'⟩ := h₂.exists_mem_Ico₀ hp (y 1)
  have hy : pair (y 0) (y 1) = y := by funext j; fin_cases j <;> rfl
  have hh : ∀ i, pair a b i ∈ Icc 0 p := by
    intro i
    fin_cases i
    · exact Ico_subset_Icc_self ha
    · exact Ico_subset_Icc_self hb
  change Q (normalPoint X y)
  rw [← hy]
  exact Eq.mpr ha' (Eq.mpr hb' (hCell (pair a b) hh))

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.tilted_cut_trace_periodic
