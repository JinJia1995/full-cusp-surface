import MHDFourCusp.FormationClock

/-!
# Recovering the extra derivative of both physical functions

The packed field has differential G in the unshifted frame. The
position is read from the physical pressure row in that same frame.
Composing each with the time translation recovers the derivatives
on the closed incoming strip, including the top.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10500
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureWord (Q symbol_regular)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof
open PressureWord.Top.Joint.Fiber.Lifted (row row_smooth readSpacing)
open PressureWord.Top.Joint.Collar (fixedEigen common_spectrum)
open scoped ContDiff

def RegularRow (i : Family) (M ε : ℝ) : Prop :=
  ∀ q : Q, dist (pressureArgs q) (MHD.rest,0) ≤ (1+M)*ε →
    ContDiffAt ℝ ∞ (row ((fixedEigen i).scaled ε)) q

theorem regular_row (i : Family) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, RegularRow i M ε := by
  obtain ⟨R,H,s⟩ := common_spectrum
  have small : ∀ᶠ ε : ℝ in 𝓝 0, (1+M)*ε < R :=
    (show ContinuousAt (fun e : ℝ => (1+M)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using s.pos)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds] with ε fee q h
  have mem := s.contains (Metric.mem_closedBall.mpr (h.trans fee.le))
  obtain ⟨_,speed,vector⟩ := s.spec i (pressureArgs q) mem
  exact row_smooth (symbol_regular (b := (fixedEigen i).scaled ε) (z := q)
    (s.ambient _ mem) speed (vector.const_smul ε))

variable {T : Angles → ℝ} {n : ℕ}

theorem recover {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {g : X → X →L[ℝ] E} {r δ : ℝ}
    (st : ContDiff ℝ (n+1 : ℕ) T) (df : DifferentiableOn ℝ f (closedStrip (-r) r δ))
    (sg : ContDiffOn ℝ n g (closedStrip (-r) r δ))
    (axis : ∀ y ∈ closedStrip (-r) r δ, ∀ p,
      fderivWithin ℝ f (closedStrip (-r) r δ) y p = g y (shiftRate T y.2.1 p)) :
    ContDiffOn ℝ (n+1 : ℕ) f (closedStrip (-r) r δ) := by
  have dt := st.differentiable (by simp)
  have sm := (place_smooth st).fderiv_right (m := (n : WithTop ℕ∞)) (by simp)
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin (unique_closed _ _ _)]
  refine ⟨df,by simp,(sg.clm_comp sm.contDiffOn).congr ?_⟩
  intro y hy
  apply ContinuousLinearMap.ext
  intro p
  rw [axis _ hy,ContinuousLinearMap.comp_apply,place_derivative dt]

variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family} {b : Budget}
    {k M ε A H K l H' V t₀ : ℝ} {Y L : Angles → ℝ}
    {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}

theorem ClosedPressureChart.recover (h : ClosedPressureChart u i b k M ε T Y L Φ F G)
    (rowOK : RegularRow i M ε) (st : ContDiff ℝ (n+1 : ℕ) T)
    (cost : ContDiffOn ℝ n G (closedStrip (-(ε^8)) (ε^8) (ε^50/16))) :
    let W := closedStrip (-(ε^8)) (ε^8) (ε^50/16)
    ContDiffOn ℝ (n+1 : ℕ) F W ∧ ContDiffOn ℝ (n+1 : ℕ) Φ W ∧
    ContDiffOn ℝ (n+1 : ℕ) (F ∘ since T) (past T (-(ε^8)) (ε^8) (ε^50/16)) ∧
    ContDiffOn ℝ (n+1 : ℕ) (Φ ∘ since T) (past T (-(ε^8)) (ε^8) (ε^50/16)) := by
  intro W
  obtain ⟨sp,sf,_,_,_,axis,_⟩ := h.1
  have field : ContDiffOn ℝ (n+1 : ℕ) F W :=
    FiniteLimit.recover st (sf.differentiableOn (by decide)) cost
      (fun y hy p => ((axis y hy).2 p).2)
  have rows : ContDiffOn ℝ n (fun y => row ((fixedEigen i).scaled ε) (F y)) W := by
    intro y hy
    have sm := rowOK (F y) (axis y hy).1
    exact (sm.of_le (show (n : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp_contDiffWithinAt y
      ((field.of_le (by simp : (n : WithTop ℕ∞) ≤ ↑(n+1 : ℕ))) _ hy)
  have position := FiniteLimit.recover st (sp.differentiableOn (by decide)) rows
    (fun y hy p => ((axis y hy).2 p).1)
  exact ⟨field,position,field.comp (since_smooth st).contDiffOn (fun _ h => h),
    position.comp (since_smooth st).contDiffOn (fun _ h => h)⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.regular_row
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.recover
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.ClosedPressureChart.recover
