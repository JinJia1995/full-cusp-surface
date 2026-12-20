import ArcCell

/-!
# Endpoint tests for the moving comparison cell

At a fixed label the trajectory and each longitudinal face are affine
in time. Their difference therefore takes its minimum at one of the
two endpoint times. The transverse faces do not move. A separate compact
rectangle gives a uniform bound for all the trajectories in the window.
-/
namespace Cusp.Reg
open Set Frame Normal SimpleWave Strip

variable {D : Type*} {ι κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {B : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R₀ : ℝ}
  {ax : Axes e t a y θ l lo up R₀}
  {R : Region e t (Axes.origin e t) ax.L E k N B} {P : MovingRegion R ax.k}
  {b : Symbols ι E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}
  {ref : Reference b f w x₀ K} {s₁ s₂ s a₁ a₂ : ℝ}

theorem BoxContains.interpolate
    (h₁ : BoxContains ax P s₁ (ref.track s₁ a₁) (ref.track s₁ a₂))
    (h₂ : BoxContains ax P s₂ (ref.track s₂ a₁) (ref.track s₂ a₂))
    (hs : s ∈ Icc s₁ s₂) :
    BoxContains ax P s (ref.track s a₁) (ref.track s a₂) := by
  obtain ⟨hl₁,hr₁,faces⟩ := h₁
  obtain ⟨hl₂,hr₂,_⟩ := h₂
  refine ⟨?_,?_,faces⟩
  · simp only [Cone.left,ite_true,Reference.track] at hl₁ hl₂ ⊢
    rcases le_total P.d.ν ((w ∘ ref.ξ) a₁) with h|h
    · linarith only [hl₁,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hs.1)]
    · linarith only [hl₂,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hs.2)]
  · simp only [Cone.right,ite_true,Reference.track] at hr₁ hr₂ ⊢
    rcases le_total ((w ∘ ref.ξ) a₂) (-P.d.ν) with h|h
    · linarith only [hr₁,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hs.1)]
    · linarith only [hr₂,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hs.2)]

end Cusp.Reg

namespace Cusp.SimpleWave.Reference
open Set Frame Normal

variable {ι : Type} {E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)}

theorem bound_tracks (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ s ∈ Icc (Plane.T w x₀-ref.r) (Plane.T w x₀+ref.r),
      ∀ u ∈ Icc (-(3*ref.r/2)) (3*ref.r/2), |ref.track s u| ≤ L₀ := by
  let I := Icc (Plane.T w x₀-ref.r) (Plane.T w x₀+ref.r)
  let J := Icc (-(3*ref.r/2)) (3*ref.r/2)
  have compact : IsCompact (I ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  have hξ : Continuous (fun p : ℝ × ℝ => ref.ξ p.2) := ref.smooth.continuous.comp continuous_snd
  have ht : Continuous (fun p : ℝ × ℝ => ref.track p.1 p.2) :=
    hξ.add (continuous_fst.mul (wave.speed.continuous.comp hξ))
  obtain ⟨L,hL⟩ := compact.exists_bound_of_continuousOn ht.continuousOn
  refine ⟨max L 1,one_pos.trans_le (le_max_right _ _),?_⟩
  intro s hs u hu
  rw [← Real.norm_eq_abs]
  exact (hL (s,u) ⟨hs,hu⟩).trans (le_max_left _ _)

end Cusp.SimpleWave.Reference
