import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Cusp.LocalConstruction
open Set Metric Filter
open scoped Topology ContDiff

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem uniform_taylor_of_uniform_fderiv (B : E → F) (hB : Differentiable ℝ B)
    (hU : UniformContinuous (fderiv ℝ B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x y, ‖y-x‖ < δ →
      ‖B y - B x - fderiv ℝ B x (y-x)‖ ≤ ε * ‖y-x‖ := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hU ε hε
  refine ⟨δ / 2, by positivity, ?_⟩
  intro x y hy
  let G := fun z => B z - fderiv ℝ B x z
  have hG (z : E) : HasFDerivAt G (fderiv ℝ B z - fderiv ℝ B x) z :=
    (hB z).hasFDerivAt.sub (fderiv ℝ B x).hasFDerivAt
  have hb : y ∈ closedBall x (δ/2) := by
    exact mem_closedBall.mpr (by simpa only [dist_eq_norm] using hy.le)
  have ha : x ∈ closedBall x (δ/2) := mem_closedBall_self (by positivity)
  have hm := (convex_closedBall x (δ/2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hG z).hasFDerivWithinAt)
    (fun z hz => by
      have hz' : dist z x < δ := (mem_closedBall.mp hz).trans_lt (half_lt_self hδ)
      simpa only [dist_eq_norm] using (h hz').le) ha hb
  have eq : G y - G x = B y - B x - fderiv ℝ B x (y-x) := by
    simp only [G, map_sub]
    abel
  rwa [eq] at hm

/-- Uniform expansion of B(f(x)+Jₓu(t)) using only a uniform norm bound on
the bounded linear evaluations Jₓ. No simultaneous exceptional set is
needed and f need not be globally small. -/
theorem uniform_taylor_smoothed_path {X : Type*}
    (B : E → F) (hB : Differentiable ℝ B) (hU : UniformContinuous (fderiv ℝ B))
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hBound : ∀ y, ‖fderiv ℝ B y‖ ≤ K)
    (f : X → E) (J : X → H →L[ℝ] E) (hJ : ∀ x, ‖J x‖ ≤ C)
    {u : ℝ → H} {u' : H} {t : ℝ} (hu : HasDerivAt u u' t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x,
      ‖B (f x + J x (u s)) - B (f x + J x (u t)) -
        (s-t) • (fderiv ℝ B (f x + J x (u t)) (J x u'))‖ ≤ ε * ‖s-t‖ := by
  let L := C * (1 + ‖u'‖)
  let e₁ := ε / (2*(L+1))
  let e₂ := min 1 (ε / (2*(K*C+1)))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have he₁ : 0 < e₁ := by dsimp [e₁]; positivity
  have he₂ : 0 < e₂ := by dsimp [e₂]; positivity
  have h₁ : e₁ * L ≤ ε/2 := by
    calc
      _ ≤ e₁ * (L+1) := mul_le_mul_of_nonneg_left (by linarith) he₁.le
      _ = _ := by dsimp [e₁]; field_simp [show L+1 ≠ 0 by positivity]; ring
  have h₂ : K*C*e₂ ≤ ε/2 := by
    calc
      _ ≤ (K*C+1)*e₂ := mul_le_mul_of_nonneg_right (by linarith) he₂.le
      _ ≤ (K*C+1)*(ε/(2*(K*C+1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by field_simp [show K*C+1 ≠ 0 by positivity]; ring
  obtain ⟨δ, hδ, hT⟩ := uniform_taylor_of_uniform_fderiv B hB hU he₁
  have hsmall : ∀ᶠ s in 𝓝 t, ‖s-t‖ < δ/(L+1) := by
    have h : ContinuousAt (fun s : ℝ => s-t) t := continuousAt_id.sub continuousAt_const
    exact h.norm (Iio_mem_nhds (show ‖t-t‖ < δ/(L+1) by rw [sub_self, norm_zero]; positivity))
  have hu2 := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hu)) he₂
  filter_upwards [hsmall, hu2] with s hs htime
  intro x
  let a := f x + J x (u t)
  let b := f x + J x (u s)
  have hJbound (v : H) : ‖J x v‖ ≤ C * ‖v‖ :=
    ((J x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hJ x) (norm_nonneg _))
  have hb : b-a = J x (u s-u t) := by simp [a,b,map_sub]
  have hdiff : ‖u s-u t‖ ≤ (1+‖u'‖)*‖s-t‖ := by
    calc
      _ = ‖(u s-u t-(s-t) • u')+(s-t) • u'‖ := by rw [sub_add_cancel]
      _ ≤ ‖u s-u t-(s-t) • u'‖+‖(s-t) • u'‖ := norm_add_le _ _
      _ ≤ e₂*‖s-t‖+‖s-t‖*‖u'‖ := by rw [norm_smul]; exact add_le_add_right htime _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (ε/(2*(K*C+1)))) (norm_nonneg (s-t))]
  have hbL : ‖b-a‖ ≤ L*‖s-t‖ := by
    rw [hb]
    exact (hJbound _).trans ((mul_le_mul_of_nonneg_left hdiff hC).trans_eq (mul_assoc _ _ _).symm)
  have hbδ : ‖b-a‖ < δ := hbL.trans_lt <|
    (mul_le_mul_of_nonneg_right (show L ≤ L+1 by linarith) (norm_nonneg _)).trans_lt
      (by have := (lt_div_iff₀ (show 0 < L+1 by positivity)).mp hs; simpa [mul_comm] using this)
  have htaylor := hT a b hbδ
  have hre : fderiv ℝ B a (b-a) - (s-t) • (fderiv ℝ B a (J x u')) =
      fderiv ℝ B a (J x (u s-u t-(s-t) • u')) := by
    simp only [hb, map_sub, map_smul]
  have hr' : ‖fderiv ℝ B a (J x (u s-u t-(s-t) • u'))‖ ≤ (ε/2)*‖s-t‖ :=
    calc
      _ ≤ K * ‖J x (u s-u t-(s-t) • u')‖ :=
        ((fderiv ℝ B a).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hBound a) (norm_nonneg _))
      _ ≤ K * (C * (e₂ * ‖s-t‖)) := mul_le_mul_of_nonneg_left
        ((hJbound _).trans (mul_le_mul_of_nonneg_left htime hC)) hK
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h₂ (norm_nonneg (s-t))
  change ‖B b - B a - (s-t) • (fderiv ℝ B a (J x u'))‖ ≤ _
  calc
    _ = ‖(B b-B a-fderiv ℝ B a (b-a)) +
          (fderiv ℝ B a (b-a) - (s-t) • (fderiv ℝ B a (J x u')))‖ := by
      congr 1
      abel
    _ ≤ ‖B b-B a-fderiv ℝ B a (b-a)‖ + ‖fderiv ℝ B a (b-a) -
          (s-t) • (fderiv ℝ B a (J x u'))‖ := norm_add_le _ _
    _ ≤ (ε/2)*‖s-t‖ + (ε/2)*‖s-t‖ := by
      rw [hre]
      exact add_le_add (htaylor.trans ((mul_le_mul_of_nonneg_left hbL he₁.le).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h₁ (norm_nonneg (s-t))))) hr'
    _ = _ := by ring

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.uniform_taylor_smoothed_path
