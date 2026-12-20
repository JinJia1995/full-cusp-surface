import Germ

/-!
# Comparing a differentiated field with its smooth reference

The pointwise error scale may vary with the sample. The reference is
bounded at every order. We use a uniform bound on the actual field
only through order K. In a product of total order at most 2K+1 at
least one of the two differentiated fields has order at most K.
-/
namespace Cusp.Entry

def Control {I E : Type*} [NormedAddCommGroup E] (δ : I → ℝ) (K p : ℕ) (f g : I → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖g i‖ ≤ C ∧ (p ≤ K → ‖f i‖ ≤ C) ∧ ‖f i - g i‖ ≤ C * |δ i|

variable {I E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {δ : I → ℝ} {K p q : ℕ} {f g : I → E}

theorem Control.mono (h : Control δ K p f g) (hp : p ≤ q) : Control δ K q f g := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun i => ⟨(h i).1,fun hq => (h i).2.1 (hp.trans hq),(h i).2.2⟩⟩

theorem Control.add {u v : I → E} (h : Control δ K p f g) (h' : Control δ K p u v) :
    Control δ K p (fun i => f i + u i) (fun i => g i + v i) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := h'
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro i
  obtain ⟨hg,hf,hd⟩ := h i
  obtain ⟨hv,hu,he⟩ := k i
  refine ⟨(norm_add_le _ _).trans (add_le_add hg hv),
    fun hp => (norm_add_le _ _).trans (add_le_add (hf hp) (hu hp)),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hd he)

theorem Control.prod {u v : I → F} (h : Control δ K p f g) (h' : Control δ K p u v) :
    Control δ K p (fun i => (f i,u i)) (fun i => (g i,v i)) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := h'
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro i
  obtain ⟨hg,hf,hd⟩ := h i
  obtain ⟨hv,hu,he⟩ := k i
  refine ⟨max_le_max hg hv,fun hp => max_le_max (hf hp) (hu hp),?_⟩
  exact max_le (hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

theorem control_pi {ι : Type*} [Fintype ι] {u v : I → ι → E}
    (h : ∀ j, Control δ K p (fun i => u i j) (fun i => v i j)) :
    Control δ K p u v := by
  unfold Control at h
  choose C hC using h
  have hn (j) : 0 ≤ C j := (hC j).1
  have hs : 0 ≤ ∑ j, C j := Finset.sum_nonneg (fun j _ => hn j)
  have hle (j) : C j ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ j)
  refine ⟨_,hs,fun i => ⟨(pi_norm_le_iff_of_nonneg hs).mpr ?_,
    fun hp => (pi_norm_le_iff_of_nonneg hs).mpr ?_,
    (pi_norm_le_iff_of_nonneg (mul_nonneg hs (abs_nonneg _))).mpr ?_⟩⟩
  · exact fun j => ((hC j).2 i).1.trans (hle j)
  · exact fun j => (((hC j).2 i).2.1 hp).trans (hle j)
  · exact fun j => ((hC j).2 i).2.2.trans
      (mul_le_mul_of_nonneg_right (hle j) (abs_nonneg _))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Replace the higher derivative first so that its difference is
multiplied by a bounded factor. -/
theorem Control.apply {A B : I → E →L[ℝ] F} (h : Control δ K p A B)
    (h' : Control δ K q f g) (hp : p+q ≤ 2*K+1) :
    Control δ K (p+q) (fun i => A i (f i)) (fun i => B i (g i)) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := h'
  have hCD := mul_nonneg hC hD
  have hle : C*D ≤ C*D+C*D := le_add_of_nonneg_right hCD
  refine ⟨_,hCD.trans hle,?_⟩
  intro i
  obtain ⟨hB,hA,hL⟩ := h i
  obtain ⟨hg,hf,hd⟩ := k i
  refine ⟨((B i).le_opNorm _).trans
    ((mul_le_mul hB hg (norm_nonneg _) hC).trans hle),?_,?_⟩
  · intro hn
    exact ((A i).le_opNorm _).trans
      ((mul_le_mul (hA (by omega)) (hf (by omega)) (norm_nonneg _) hC).trans hle)
  · have d₁ (L : E →L[ℝ] F) (h₁ : ‖L‖ ≤ C) :
        ‖L (f i) - L (g i)‖ ≤ C*D * |δ i| := by
      rw [← map_sub,mul_assoc]
      exact (L.le_opNorm _).trans (mul_le_mul h₁ hd (norm_nonneg _) hC)
    have d₂ (u : E) (h₂ : ‖u‖ ≤ D) :
        ‖A i u - B i u‖ ≤ C*D * |δ i| := by
      change ‖(A i - B i) u‖ ≤ _
      rw [mul_right_comm C D]
      exact ((A i - B i).le_opNorm _).trans
        (mul_le_mul hL h₂ (norm_nonneg _) (mul_nonneg hC (abs_nonneg _)))
    have tri (u v w : F) : ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (u-v) (v-w)
    rw [add_mul]
    by_cases hlow : p ≤ K
    · exact (tri _ (A i (g i)) _).trans (add_le_add (d₁ _ (hA hlow)) (d₂ _ hg))
    · exact (tri _ (B i (f i)) _).trans (add_le_add (d₂ _ (hf (by omega))) (d₁ _ hB))

end Cusp.Entry
