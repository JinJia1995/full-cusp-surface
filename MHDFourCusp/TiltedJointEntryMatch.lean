import MHDFourCusp.TiltedChartUniformClock
import MHDFourCusp.TiltedChartEntryWords
import MHDFourCusp.TiltedChartFlatEntry
import MHDFourCusp.TiltedLowerClockScale
import MHDFourCusp.HighEntrance

/-!
# Transferring ordinary words and the angular margin to a matched entrance

Agreement of the packed state is enough for the *positive* derivatives of
position. The time letter uses the actual value equation. In particular,
one need not require agreement of the absolute position or of its jets
as an extra hypothesis of the energy estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open PressureRows (Chart db dy)
open PressureEnergy (Box event)
open MHDFourCusp.Terminal (Reference)
open MHDFourCusp.Terminal.EntranceCell.Dilation (Ordinary Measured)
open MHDFourCusp.Regional (planeProj planeProj_trans)
open FullCover (Angles Slope)
open Fiber
open Divergence (dt)
open MaterialShrink (normalUnits)

variable {q f : Chart} {x : Point} {α : Word} {n : ℕ} {t₀ ε d A L C : ℝ}
  {y : Strip.Point 2} {w : Slope}

theorem first_position_germ (row : q.e = f.e) (hq : Smooth q x) (hf : Smooth f x)
    (h : state q =ᶠ[𝓝 x] state f) (j : Index) :
    step j q.Φ =ᶠ[𝓝 x] step j f.Φ := by
  cases j with
  | none =>
    refine hq.values.2.trans (EventuallyEq.trans ?_ hf.values.2.symm)
    filter_upwards [h] with z hz
    simp only [Top.rhs,Function.comp_apply,hz,row]
  | some j =>
    cases j using Fin.cases with
    | zero => exact h.mono fun _ hz => congrArg (fun v : Q => v.2.1.1) hz
    | succ k => exact h.mono fun _ hz => congrArg (fun v : Q => v.2.1.2 k) hz

theorem positive_position_germ (row : q.e = f.e) (hq : Smooth q x) (hf : Smooth f x)
    (h : state q =ᶠ[𝓝 x] state f) (ha : 0 < α.length) :
    jet α q.Φ =ᶠ[𝓝 x] jet α f.Φ := by
  cases α with
  | nil => simp at ha
  | cons j β =>
    rw [jet_cons,jet_cons]
    exact jet_congr (first_position_germ row hq hf h j) β

theorem affine_entrance (t₀ ε : ℝ) (ψ : Point → ℝ) :
    affineClock (Cartesian.time 2) (t₀ • dt) (lowerLapse ψ ε) = entranceClock t₀ ε ψ := by
  funext x
  simp only [affineClock, PressureRows.clockChange, lowerLapse, add_sub_cancel_left]
  rfl

/-- Low and high budgets stay separate. The high price depends only on
the prescribed energy order n and the *ordinary* comparison constant. -/
theorem matched_words (z : Angles) (he : ε ∈ Ioc 0 1) (hs : ε*d ≤ 1/12)
    (hw : ‖w‖ ≤ d) (row : q.e = f.e)
    (hq : Smooth q (atLabel t₀ y)) (hf : Smooth f (atLabel t₀ y))
    (h : state q =ᶠ[𝓝 (atLabel t₀ y)] state f)
    (lo : Ordinary f (atLabel t₀ y) 13 L)
    (res : ∀ α : Word, α.length ≤ 13 →
      ‖(jet α (state f) (atLabel t₀ y)).2.2‖ ≤ (C+1)*ε^2)
    (hi : Ordinary f (atLabel t₀ y) n A) :
    let F := affineClock (Cartesian.time 2) (t₀ • dt) (lowerLapse (torusProfile z d w) ε)
    let B₀ := uniformClockCost 13 (max L (C+1))
    (∀ α : Word, α.length ≤ 13 →
      ‖jet α (LowerMatrix.normalized ε ∘ state q ∘ F) (event 0 y)‖ ≤ B₀) ∧
    (∀ α : Word, 0 < α.length → α.length ≤ n →
      ‖Recovery.Product.pulledStateJet q F α (event 0 y)‖ ≤ uniformClockCost n A ∧
      ‖Recovery.Product.pulledPositionJet q F α (event 0 y)‖ ≤ uniformClockCost n A) := by
  rw [affine_entrance]
  intro F B₀
  refine ⟨torus_clock_normalized_jet z he.1 he.2 hs hw hq h lo.packed res,?_⟩
  intro α ha hn
  constructor
  · refine torus_clock_jet_uniform z he.1.le hs hw hq.packed ?_ α hn
    intro β hb
    rw [(jet_congr h β).eq_of_nhds]
    exact hi.packed β hb
  · refine torus_clock_jet_uniform_of_pos z he.1.le hs hw hq.graph ?_ α hn ha
    intro β hb hp
    rw [(positive_position_germ row hq hf h hp).eq_of_nhds,Real.norm_eq_abs]
    exact hi.position β (hb.trans (Nat.le_succ n)) hp

variable {i : Family} {R : ℝ} {U : PlaneRays.Profile} {τ a X : Family → ℝ}
  {p : Reference ε 1 R U τ a X i} {B : Box}

/-- The two angular differentiations of the first angular derivative
are obtained on exactly the same entrance cell as the low comparison. -/
theorem angular_words (he : ε ∈ Ioc 0 1) (low : Measured B f p 13 L) :
    B.On (fun x => EntryWords f x L (1*ε^53)) := by
  intro s hs z hz
  obtain ⟨v,hv⟩ := low.comparison s hs z hz
  exact EntryWords.of_comparison he.1 he.2 (by decide : 3 ≤ 13) planeProj
    planeProj_trans p.Φ v (low.regular s hs z hz).position hv.position

theorem angular_small :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 4*Real.pi*(1*ε^53) ≤ 1*ε^52 ∧ 1*ε^52 ≤ ε^5 := by
  have h : ∀ᶠ ε : ℝ in 𝓝 0, 4*Real.pi*ε < 1 :=
    (show ContinuousAt (fun e : ℝ => 4*Real.pi*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, Ioc_mem_nhdsGT zero_lt_one]
    with ε fee he
  refine ⟨?_,by rw [one_mul]; exact pow_le_pow_of_le_one he.1.le he.2 (by decide)⟩
  rw [show 4*Real.pi*(1*ε^53) = 4*Real.pi*ε*ε^52 by ring]
  exact mul_le_mul_of_nonneg_right fee.le (sq_nonneg (ε^26) |>.trans_eq (by ring))

theorem angular_oscillation (he : ε ∈ Ioc 0 1) (low : Measured B f p 13 L)
    (smooth : ∀ z ∈ Icc B.lo B.hi, Smooth f (event B.start z))
    (width : ∀ j : Fin 2, B.hi j.succ - B.lo j.succ ≤ 2*Real.pi) :
    ∀ y z : Cell B, y.val 0 = z.val 0 →
      |f.J (event B.start y) - f.J (event B.start z)| ≤ 4*Real.pi*(1*ε^53) := by
  refine transverse_oscillation (f := f.J) (s := B.start) width
    (fun z hz => ((smooth z hz).valid.J_D db).diff) ?_
  intro z hz j
  exact (angular_words he low B.start (left_mem_Icc.mpr B.time) z hz).angles j [] (by decide)

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.matched_words
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.angular_oscillation
