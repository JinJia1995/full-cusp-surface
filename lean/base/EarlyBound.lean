import RegComparison

/-!
# Uniform comparison up to a variable end time

The energy growth factor is computed on the fixed time interval.
The reference and the solution need only satisfy the equations and
the face conditions on the shorter interval under consideration.
All uses of the bootstrap take place on that shorter interval.
-/
namespace Cusp.Reg.System
open Entry Chain Set LocalEnergy Strip

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n K N : ℕ} {lo up : Point n} {e : κ → D} {t : κ} {σ : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}
  {a b r : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  (s : System e t σ C B F K N)

set_option maxHeartbeats 1800000 in
theorem prefix_comparison (d : CellData lo up e t σ o L)
    (hN : K + Weights.sob (n+1) ≤ N) (hab : a ≤ b) (hr : 0 < r) :
    ∃ G ε : ℝ, 0 < G ∧ 0 < ε ∧ ∀ (u v : D → E), ∀ h ∈ Icc a b,
      s.Regular lo up o L a h r u v →
      mass e t N lo up o L u v a ≤ ε →
      ∀ τ ∈ Icc a h, mass e t N lo up o L u v τ ≤ G * mass e t N lo up o L u v a ∧
        ∀ z, s.At u v (liftCell lo up o L τ z) := by
  obtain ⟨A,hA,embed⟩ := low_uniform (E := E) d.widths L e t σ s.spatial d.normal hN
  obtain ⟨G,hG,est⟩ := s.conditional d a b
  let δ := (r / (1+A))^2
  have hδ : 0 < δ := by unfold δ; positivity
  let ε := δ/(2+G)
  have hε : 0 < ε := div_pos hδ (by positivity)
  refine ⟨G,ε,hG,hε,?_⟩
  intro u v h hh p hi
  let f := mass e t N lo up o L u v
  have first : f a < δ := lt_of_le_of_lt hi (by
    change δ/(2+G) < δ
    exact div_lt_self hδ (by linarith only [hG]))
  have next : G * f a < δ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi hG.le) ?_
    change G * (δ/(2+G)) < δ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 2+G),mul_comm G]
    exact mul_lt_mul_of_pos_left (by linarith) hδ
  have good (τ) (hτ : τ ∈ Icc a h) (small : f τ ≤ δ) (z : Icc lo up) :
      s.At u v (liftCell lo up o L τ z) := by
    refine p.at_of_close hr (by omega) hτ z ?_
    intro α hα ht
    have hp : A * Real.sqrt (f τ) ≤ r := by
      have h₁ := Real.sqrt_le_sqrt small
      unfold δ at h₁
      rw [Real.sqrt_sq (by positivity : 0 ≤ r/(1+A))] at h₁
      refine (mul_le_mul_of_nonneg_left h₁ hA).trans ?_
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+A),mul_comm A]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr.le
    exact (embed (o τ) u v p.hu p.hv α hα ht z).trans hp
  have run (w) (hw : w ∈ Icc a h) (pre : ∀ τ ∈ Icc a w, f τ ≤ δ) : f w ≤ G * f a := by
    have time : w ∈ Icc a b := ordConnected_Icc.out (left_mem_Icc.mpr hab) hh hw
    have sub : Icc a w ⊆ Icc a h := Icc_subset_Icc_right hw.2
    exact est u v w time (fun τ hτ => good τ (sub hτ) (pre τ hτ))
      (fun τ hτ => p.faces τ (sub hτ))
  have bound := prevent_exit hh.1 (d.mass_cont N p.hu p.hv).continuousOn hδ first next run
  intro τ hτ
  exact ⟨bound τ hτ,good τ hτ ((bound τ hτ).trans next.le)⟩

end Cusp.Reg.System
