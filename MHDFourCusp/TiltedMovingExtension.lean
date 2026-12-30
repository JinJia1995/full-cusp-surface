import MHDFourCusp.TiltedMovingClosed

/-!
# Original-coordinate derivatives on the last face

The inverse of the flattening restores the time derivative at fixed
physical angle and label. The derivative below is the extension of
the interior derivative on all axes, not just tangent to the face.
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Angles → ℝ} {a b τ B : ℝ} {f : X → E} {x : X}

theorem past_iff :
    x ∈ past T a b τ ↔ T x.2.1 - τ < x.1 ∧ x.1 ≤ T x.2.1 ∧ x.2 ∈ slab a b := by
  change (x.1 - T x.2.1 ∈ Ioc (-τ) 0 ∧ x.2 ∈ slab a b) ↔ _
  rw [mem_Ioc,sub_nonpos,and_assoc]
  constructor
  · exact fun h => ⟨by linarith only [h.1],h.2⟩
  · exact fun h => ⟨by linarith only [h.1],h.2⟩

theorem incoming_deriv {L : X → X →L[ℝ] E} (g : ContDiff ℝ 1 T)
    (onStrip : ∀ y ∈ closedStrip a b τ,
      HasFDerivWithinAt (attach T f) ((L y).comp (fderiv ℝ (place T) y))
        (closedStrip a b τ) y)
    (hx : x ∈ past T a b τ) :
    HasFDerivWithinAt (incoming T f) (L (since T x)) (past T a b τ) x := by
  have h : MapsTo (since T) (past T a b τ) (closedStrip a b τ) := fun _ hv => hv
  have ds := ((since_smooth g).differentiable le_rfl x).hasFDerivAt
  have dp := ((place_smooth g).differentiable le_rfl (since T x)).hasFDerivAt
  have der := (onStrip _ (h hx)).comp x ds.hasFDerivWithinAt h
  have eq : place T ∘ since T = id := by funext y; simp [place,since,inset_eq]
  have inverse := dp.comp x ds
  rw [eq] at inverse
  have cancel := inverse.unique (hasFDerivAt_id (𝕜 := ℝ) x)
  rw [ContinuousLinearMap.comp_assoc,cancel,ContinuousLinearMap.comp_id] at der
  exact der

theorem incoming_step (n : ℕ) {A : X → X →L[ℝ] E}
    (lo : ∀ z, τ < T z) (g : ContDiff ℝ (n+1 : ℕ) T)
    (step : ∀ v ∈ below T a b, HasFDerivAt f (A v) v)
    (trace : ∀ z ∈ slab a b,
      Tendsto (fun r => f (inset T r z)) (𝓝[<] 0) (𝓝 (terminal T f z)))
    {L : X → X →L[ℝ] E} (reg : ContDiffOn ℝ n L (closedStrip a b τ))
    (agree : ∀ y ∈ openStrip a b τ, L y = A (place T y)) :
    ContDiffOn ℝ (n+1 : ℕ) (incoming T f) (past T a b τ) ∧
    ∀ y ∈ past T a b τ,
      HasFDerivWithinAt (incoming T f) (L (since T y)) (past T a b τ) y := by
  obtain ⟨r,d⟩ := attach_step n lo g step trace reg agree
  exact ⟨incoming_smooth g r,fun _ hy => incoming_deriv (g.of_le (by simp)) d hy⟩

theorem incoming_jet [CompleteSpace E] (n : ℕ)
    (hτ : 0 < τ) (lo : ∀ z, τ < T z) (g : ContDiff ℝ (n+1 : ℕ) T)
    (smooth : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (bound : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ n+2 → ‖iteratedFDeriv ℝ j f v‖ ≤ B) :
    ContDiffOn ℝ (n+1 : ℕ) (incoming T f) (past T a b τ) ∧
    ∀ y ∈ past T a b τ,
      HasFDerivWithinAt (incoming T f) (incoming T (fderiv ℝ f) y) (past T a b τ) y := by
  have sm₁ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ f) v :=
    (smooth v hv).fderiv_right (by simp)
  have shift (v) (hv : v ∈ below T a b) (j : ℕ) (hj : j ≤ n+1) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ f) v‖ ≤ B := by
    rw [norm_iteratedFDeriv_fderiv]
    exact bound v hv _ (Nat.succ_le_succ hj)
  have first (v) (hv : v ∈ below T a b) : ‖fderiv ℝ f v‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using shift v hv 0 (Nat.zero_le _)
  have reg := attach_smooth n hτ lo (g.of_le (by simp)) sm₁ shift
  exact incoming_step n lo g
    (fun v hv => ((smooth v hv).differentiableAt (by simp)).hasFDerivAt)
    (fun _ hx => (uniform hτ lo smooth first).1.tendsto_at hx) reg
    (fun _ hy => if_pos hy.1.2)

#print axioms incoming_step
#print axioms incoming_jet
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
