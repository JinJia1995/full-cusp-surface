import MHDFourCusp.PressureGain

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.ShortStrip
open Cusp Set Filter Topology

def threeGain (A c K₉ K₄ K₁ ε : ℝ) :=
    price A c K₉ (9/10) * ε ^ ((11:ℝ)/10) +
    price A c K₄ (4/5) * ε ^ ((16:ℝ)/5) +
    price A c K₁ (1/2) * ε ^ ((35:ℝ)/2)

theorem three_gain_bound {μ : ℝ → ℝ} {a c₀ A c ε G₉ G₄ G₁ K₉ K₄ K₁ : ℝ}
    (s : Scale μ a c₀ A c ε) (hm : 0 ≤ μ a)
    (h₉ : 0 ≤ K₉) (h₄ : 0 ≤ K₄) (h₁ : 0 ≤ K₁)
    (p₉ : G₉ ≤ K₉/ε^3) (p₄ : G₄ ≤ K₄/ε^6) (p₁ : G₁ ≤ K₁/ε^7) :
    Time.potential (9/10) G₉ c₀ (μ a) + Time.potential (4/5) G₄ c₀ (μ a) +
      Time.potential (1/2) G₁ c₀ (μ a) ≤ threeGain A c K₉ K₄ K₁ ε := by
  have hc : 0 < c₀ := (mul_pos s.speed s.pos).trans_le s.fall
  have mono {θ G X : ℝ} (hθ : θ < 1) (hp : G ≤ X) :
      Time.potential θ G c₀ (μ a) ≤ Time.potential θ X c₀ (μ a) := by
    unfold Time.potential
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hp (mul_pos hc (sub_pos.mpr hθ)).le)
      (Real.rpow_nonneg hm _)
  have g₉ := (mono (by norm_num : (9:ℝ)/10 < 1) p₉).trans (power s hm h₉ (by norm_num) 3)
  have g₄ := (mono (by norm_num : (4:ℝ)/5 < 1) p₄).trans (power s hm h₄ (by norm_num) 6)
  have g₁ := (mono (by norm_num : (1:ℝ)/2 < 1) p₁).trans (power s hm h₁ (by norm_num) 7)
  unfold threeGain
  norm_num at g₉ g₄ g₁ ⊢
  exact add_le_add (add_le_add g₉ g₄) g₁

theorem three_gain_zero (A c K₉ K₄ K₁ : ℝ) :
    Tendsto (threeGain A c K₉ K₄ K₁) (𝓝 0) (𝓝 0) := by
  have aux (p H : ℝ) (hp : 0 < p) :
      Tendsto (fun x : ℝ => H * x ^ p) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne',mul_zero] using
      ((continuous_const.mul (Real.continuous_rpow_const hp.le)).tendsto (0:ℝ))
  have h := ((aux (11/10) (price A c K₉ (9/10)) (by norm_num)).add
    (aux (16/5) (price A c K₄ (4/5)) (by norm_num))).add
    (aux (35/2) (price A c K₁ (1/2)) (by norm_num))
  simpa only [threeGain,add_zero] using h

/-- A fixed bound on the initial augmented mass and the edge flux is
enough to improve the energy. The exponent 42 is a deliberately loose
allowance for an edge flux bounded by O(ε^{-8}) over the strip O(ε^{50}). -/
theorem three_gain_small (A c K₉ K₄ K₁ V K_e W : ℝ) (hW : 0 < W) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (Real.exp (threeGain A c K₉ K₄ K₁ ε)-1)*V +
        Real.exp (threeGain A c K₉ K₄ K₁ ε)*(2*K_e*ε^42) < W := by
  have he := (Real.continuous_exp.tendsto 0).comp (three_gain_zero A c K₉ K₄ K₁)
  rw [Real.exp_zero] at he
  have hp : Tendsto (fun ε : ℝ => 2*K_e*ε^42) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_pow (by decide : (42:ℕ) ≠ 0),mul_zero] using
      ((continuous_const.mul (continuous_id.pow 42)).tendsto (0:ℝ) :
      Tendsto (fun ε : ℝ => 2*K_e*ε^42) (𝓝 0) (𝓝 (2*K_e*(0:ℝ)^42)))
  have h := ((he.sub_const 1).mul_const V).add (he.mul hp)
  have h' : Tendsto (fun ε => (Real.exp (threeGain A c K₉ K₄ K₁ ε)-1)*V +
        Real.exp (threeGain A c K₉ K₄ K₁ ε)*(2*K_e*ε^42)) (𝓝 0) (𝓝 0) := by
    simpa only [sub_self,zero_mul,mul_zero,add_zero] using h
  exact (h'.mono_left nhdsWithin_le_nhds).eventually_lt_const hW

end MHDFourCusp.ShortStrip
end

#print axioms MHDFourCusp.ShortStrip.three_gain_bound
#print axioms MHDFourCusp.ShortStrip.three_gain_small
