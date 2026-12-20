import GraphInterval
import Continuation
import LabelSmall

/-!
# Removing a provisional bound on the graph

An estimate on a restricted solution improves the upper bound at
its right endpoint. Continuity excludes a first contact, so the
remaining conclusions hold on the original interval.
-/
namespace Cusp.StripNorm
open Set

theorem close_prefix {G : ℝ → ℝ} {t₀ t₁ radius h : ℝ} {P : ℝ → Prop}
    (hG : Continuous G) (hinit : G t₀ < radius) (hs : h < radius)
    (step : ∀ v ∈ Icc t₀ t₁, (∀ s ∈ Icc t₀ v, G s ≤ radius) → G v ≤ h ∧ P v) :
    ∀ v ∈ Icc t₀ t₁, G v ≤ h ∧ P v := by
  have strict : ∀ v ∈ Icc t₀ t₁, G v - radius < 0 := by
    refine Continuation.first_contact (g := fun v => G v - radius)
      (hG.sub continuous_const).continuousOn (sub_neg.mpr hinit) ?_
    intro v hv hpre
    have improved := step v hv (fun s hmem => sub_nonpos.mp (hpre s hmem))
    exact sub_neg.mpr (improved.1.trans_lt hs)
  intro v hv
  refine step v hv ?_
  intro s hmem
  exact (sub_neg.mp (strict s ⟨hmem.1,hmem.2.trans hv.2⟩)).le

/-- Choose one tolerance for the initial maximum, the entrance energy
and the weighted sum on the two collars. The same choice works for
every scale, including zero. -/
theorem prefix_small {j radius M ε₀ ε : ℝ} (hj : 0 < j) (hr : 0 < radius)
    (hM : 0 ≤ M) (h₀ : 0 < ε₀) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
      M * (ξ*δ) < radius ∧ (ξ*δ)^2 ≤ (ξ*ε₀)^2 ∧ (1+1/j)*(ξ*δ)^2 ≤ (ξ*ε)^2 := by
  obtain ⟨E,hE,hside⟩ := entrance_scale hj he
  have hp : 0 < M + 1 := by positivity
  let δ := min (radius / (M+1)) (min ε₀ E)
  have hd : 0 < δ := lt_min (div_pos hr hp) (lt_min h₀ hE)
  have hδ : δ * (M+1) ≤ radius := (le_div_iff₀ hp).mp (min_le_left _ _)
  have hi : δ ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hb : δ ≤ E := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,?_⟩
  intro ξ hx hx₁
  refine ⟨?_,pow_le_pow_left₀ (mul_nonneg hx hd.le) (mul_le_mul_of_nonneg_left hi hx) 2,?_⟩
  · have hu := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd.le hx₁) hM
    linarith only [hu,hδ,hd]
  · rw [mul_pow, mul_pow ξ ε, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hside δ hd.le hb) (sq_nonneg ξ)

end Cusp.StripNorm
