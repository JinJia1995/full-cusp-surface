import RegSlab

/-!
# Spatial comparison with a smooth reference from the initial slice

On the reference side we prescribe pointwise bounds and a fixed
margin in the compact range. For the actual solution both the range
and all low spatial bounds follow from the bootstrap on the energy.
-/
namespace Cusp.Reg
open Entry Chain Filter Set LocalEnergy MeasureTheory Strip
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {e : κ → D} {t : κ} {σ : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}
  {a b : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {u v : D → E}

namespace System

variable (s : System e t σ C B F K N)

/-- These assumptions concern the equations and the reference, with no
smallness condition on the actual solution at positive times. -/
structure Regular (lo up : Point n) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (a b r : ℝ) (u v : D → E) : Prop where
  hu : ContDiff ℝ ∞ u
  hv : ContDiff ℝ ∞ v
  left : ∀ τ ∈ Icc a b, ∀ z, Solves e t σ C u (liftCell lo up o L τ z)
  right : ∀ τ ∈ Icc a b, ∀ z, Solves e t σ C v (liftCell lo up o L τ z)
  faces : ∀ τ ∈ Icc a b, Faces (liftCell lo up o L τ) u v
  margin : ∀ τ ∈ Icc a b, ∀ z, Metric.closedBall (v (liftCell lo up o L τ z)) r ⊆ s.W
  ref : ∀ τ ∈ Icc a b, ∀ z, ∀ α : List κ, α.length ≤ N+2 → t ∉ α →
    ‖mixed e α v (liftCell lo up o L τ z)‖ + r ≤ s.L

variable {s} {r τ : ℝ}

omit [DecidableEq κ] [Fintype κ] in
theorem Regular.at_of_close (p : s.Regular lo up o L a b r u v)
    (hr : 0 < r) (hk : K ≤ N) (hτ : τ ∈ Icc a b) (z : Icc lo up)
    (close : ∀ α : List κ, α.length ≤ K+1 → t ∉ α →
      ‖mixed e α u (liftCell lo up o L τ z) - mixed e α v (liftCell lo up o L τ z)‖ ≤ r) :
    s.At u v (liftCell lo up o L τ z) := by
  refine ⟨p.hu,p.hv,p.margin τ hτ z ?_,p.margin τ hτ z (Metric.mem_closedBall_self hr.le),
    p.left τ hτ z,p.right τ hτ z,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_eq_norm]
    exact close [] (by simp) (by simp)
  · intro α ha ht
    have h := p.ref τ hτ z α (by omega) ht
    have step := add_le_add (close α ha ht)
      (le_refl ‖mixed e α v (liftCell lo up o L τ z)‖)
    rw [add_comm _ r] at h
    refine le_trans ?_ (step.trans h)
    simpa only [sub_add_cancel] using norm_add_le
      (mixed e α u (liftCell lo up o L τ z) - mixed e α v (liftCell lo up o L τ z))
      (mixed e α v (liftCell lo up o L τ z))
  · intro α ha ht
    exact (le_add_of_nonneg_right hr.le).trans (p.ref τ hτ z α ha ht)

variable [CompleteSpace E] (s : System e t σ C B F K N)

set_option maxHeartbeats 1800000 in
theorem comparison (d : CellData lo up e t σ o L)
    (hN : K + Weights.sob (n+1) ≤ N) (hab : a ≤ b) (hr : 0 < r) :
    ∃ G ε : ℝ, 0 < G ∧ 0 < ε ∧ ∀ (u v : D → E),
      s.Regular lo up o L a b r u v →
      mass e t N lo up o L u v a ≤ ε →
      ∀ τ ∈ Icc a b, mass e t N lo up o L u v τ ≤ G * mass e t N lo up o L u v a ∧
        ∀ z, s.At u v (liftCell lo up o L τ z) := by
  obtain ⟨A,hA,embed⟩ := low_uniform (E := E) d.widths L e t σ s.spatial d.normal hN
  obtain ⟨G,hG,est⟩ := s.conditional d a b
  let δ := (r / (1+A))^2
  have hδ : 0 < δ := by unfold δ; positivity
  let ε := δ/(2+G)
  have hε : 0 < ε := div_pos hδ (by positivity)
  refine ⟨G,ε,hG,hε,?_⟩
  intro u v p hi
  let f := mass e t N lo up o L u v
  have first : f a < δ := lt_of_le_of_lt hi (by
    change δ/(2+G) < δ
    exact div_lt_self hδ (by linarith))
  have next : G * f a < δ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi hG.le) ?_
    change G * (δ/(2+G)) < δ
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2+G), mul_comm G]
    exact mul_lt_mul_of_pos_left (by linarith) hδ
  have good (τ) (hτ : τ ∈ Icc a b) (h : f τ ≤ δ) (z : Icc lo up) :
      s.At u v (liftCell lo up o L τ z) := by
    refine p.at_of_close hr (by omega) hτ z ?_
    intro α hα ht
    have hp : A * Real.sqrt (f τ) ≤ r := by
      have h₁ := Real.sqrt_le_sqrt h
      unfold δ at h₁
      rw [Real.sqrt_sq (by positivity : 0 ≤ r/(1+A))] at h₁
      refine (mul_le_mul_of_nonneg_left h₁ hA).trans ?_
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+A),mul_comm A]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr.le
    exact (embed (o τ) u v p.hu p.hv α hα ht z).trans hp
  have run (h) (hh : h ∈ Icc a b) (pre : ∀ τ ∈ Icc a h, f τ ≤ δ) : f h ≤ G * f a :=
    est u v h hh (fun τ hτ => good τ ⟨hτ.1,hτ.2.trans hh.2⟩ (pre τ hτ))
      (fun τ hτ => p.faces τ ⟨hτ.1,hτ.2.trans hh.2⟩)
  have bound := prevent_exit hab (d.mass_cont N p.hu p.hv).continuousOn hδ first next run
  intro τ hτ
  exact ⟨bound τ hτ,good τ hτ ((bound τ hτ).trans next.le)⟩

end System

end
end Cusp.Reg
