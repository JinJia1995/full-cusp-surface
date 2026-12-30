import MHDFourCusp.GeneralJetLinear

/-!
# Label derivatives of the physical eight-dimensional state

The mixed estimate is given componentwise. We recover the norm
of the same Euclidean state, including every fixed slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 340000
noncomputable section
namespace MHDFourCusp.MHD.General
open Triple
open PlaneEquations (Point pulled Field Scalar)
open scoped ContDiff

theorem slot_norm {u : State} {C : ℝ} (h : ∀ l, |u l| ≤ C) : ‖u‖ ≤ 3*C := by
  have hc := (abs_nonneg _).trans (h p)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (g := fun _ => C^2) fun l _ => ?_).trans ?_
  · rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h l) _
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Slot = 8 by decide,nsmul_eq_mul]
  norm_num
  nlinarith [sq_nonneg C]

theorem pulled_jet {b C D ε : ℝ} {i : Family} {N n : ℕ}
    {U : Field} {X : Scalar} {z : Point}
    (hs : ContDiffAt ℝ ∞ (pulled U X) z) (hn : 1 ≤ N)
    (hb : Mixed.Bounds i U X z N n D ε)
    (h₀ : ‖pulled U X z - background b‖ ≤ C*ε) :
    ‖lift (0,1) (pulled U X) z - ((background b,0,0) : Triple State)‖ ≤ max (C*ε) (3*(D*ε)) := by
  have hw (l : Slot) := lift_linear (0,1) (coord l) hs
  have h₁ (l : Slot) : |(lift (0,1) (pulled U X) z).2.1 l| ≤ D*ε := by
    change |(linear (coord l) (lift (0,1) (pulled U X) z)).2.1| ≤ D*ε
    rw [← hw]
    exact hb (.stateLabel l) 0 0 (Nat.zero_le _)
  have h₂ (l : Slot) : |(lift (0,1) (pulled U X) z).2.2 l| ≤ D*ε := by
    change |(linear (coord l) (lift (0,1) (pulled U X) z)).2.2| ≤ D*ε
    rw [← hw]
    exact hb (.stateLabel l) 1 0 hn
  apply Triple.norm_le.mpr
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero]
  exact ⟨h₀.trans (le_max_left _ _),(slot_norm h₁).trans (le_max_right _ _),
    (slot_norm h₂).trans (le_max_right _ _)⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.pulled_jet
