import FullCuspReduction
import FullCuspProduce

/-!
# Selecting the angular curvature and the physical perturbation size

The error in the Hessian test is quadratic in the clock curvature
when the perturbation is zero. We first fix a positive curvature and
then choose a sufficiently small *physical* perturbation. The bound
holds for every height in a common time window.
-/

namespace Cusp.FullClock
open Set Filter FullSchur FullAtlas FullAtlas.Cuts
open scoped Topology
noncomputable section

def cost (k K t κ e : ℝ) :=
  2 * ((K*loss k K)*(9*t*κ)^2 + 2*(e*loss k K)*(9*t*κ) + e*loss k K)

theorem cost_le {k K t s κ e d : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (ht : 0 ≤ t) (hts : t ≤ s)
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (hed : e ≤ d) :
    cost k K t κ e ≤ cost k K s κ d := by
  have hl : 0 ≤ loss k K := add_nonneg zero_le_one (div_nonneg hK hk.le)
  have hs := ht.trans hts
  have hd := he.trans hed
  have h₁ : 9*t*κ ≤ 9*s*κ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts (by norm_num)) hκ
  have h₂ : e*loss k K ≤ d*loss k K := mul_le_mul_of_nonneg_right hed hl
  unfold cost
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) (mul_nonneg hK hl))
    (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))
      h₁ (by positivity) (by positivity))) h₂) (by norm_num)

structure Budget (τ T k K μ width D κ ε : ℝ) : Prop where
  radius : 0 < κ
  small : κ ≤ 1/12
  time : 160*T*κ ≤ τ
  width_bound : width*ε < (T/2)*κ/20
  mixed : D*ε ≤ K
  curvature : cost k K (3*T) κ (D*ε) < μ*((T/2)/2)*κ

theorem choose_budget {τ T k K μ δ : ℝ} (hτ : 0 < τ) (hT : 0 < T) (hK : 0 < K)
    (hμ : 0 < μ) (hδ : 0 < δ) (width D : ℝ) :
    ∃ κ ε₀ : ℝ, 0 < κ ∧ κ ≤ δ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → Budget τ T k K μ width D κ ε := by
  let coeff := 2*(K*loss k K)*(9*(3*T))^2
  have cc : Continuous (fun a : ℝ => coeff*a) := continuous_const.mul continuous_id
  have openκ : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ δ ∧ a ≤ 1/12 ∧ 160*T*a ≤ τ ∧
      coeff*a < μ*((T/2)/2) := by
    have e₁ : ∀ᶠ a : ℝ in 𝓝 0, 160*T*a < τ :=
      ((continuous_const.mul continuous_id).tendsto (0:ℝ)).eventually
        (gt_mem_nhds (by simpa using hτ : 160*T*(0:ℝ) < τ))
    have e₂ : ∀ᶠ a : ℝ in 𝓝 0, coeff*a < μ*((T/2)/2) :=
      (cc.tendsto 0).eventually (gt_mem_nhds (by rw [mul_zero];positivity))
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [gt_mem_nhds hδ,gt_mem_nhds (by norm_num : (0:ℝ) < 1/12),e₁,e₂]
      with a h₁ h₂ h₃ h₄ using ⟨h₁.le,h₂.le,h₃.le,h₄⟩
  obtain ⟨κ,small,hκ⟩ := (openκ.and self_mem_nhdsWithin).exists
  change 0 < κ at hκ
  obtain ⟨hd,hs,ht,hraw⟩ := small
  have hc : cost k K (3*T) κ 0 < μ*((T/2)/2)*κ := by
    have h := mul_lt_mul_of_pos_right hraw hκ
    calc
      _ = coeff * κ * κ := by unfold cost coeff; ring
      _ < _ := h
  have ce : Continuous (fun ε : ℝ => cost k K (3*T) κ (D*ε)) := by
    unfold cost
    fun_prop
  have wz : 0 < (T/2)*κ/20 := by positivity
  have openε : ∀ᶠ ε : ℝ in 𝓝 0, Budget τ T k K μ width D κ ε := by
    have hw : ∀ᶠ ε : ℝ in 𝓝 0, width*ε < (T/2)*κ/20 :=
      ((continuous_const.mul continuous_id).tendsto (0:ℝ)).eventually
        (gt_mem_nhds (by simpa using wz : width*0 < _))
    have hD : ∀ᶠ ε : ℝ in 𝓝 0, D*ε < K :=
      ((continuous_const.mul continuous_id).tendsto (0:ℝ)).eventually
        (gt_mem_nhds (by simpa using hK : D*0 < K))
    filter_upwards [hw,hD,(ce.tendsto 0).eventually
      (gt_mem_nhds (by simpa using hc : cost k K (3*T) κ (D*0) < μ*((T/2)/2)*κ))]
      with ε a b c using ⟨hκ,hs,ht,a,b.le,c⟩
  obtain ⟨r,hr,mem⟩ := Metric.eventually_nhds_iff.mp openε
  refine ⟨κ,r/2,hκ,hd,by positivity,fun ε he hs => mem ?_⟩
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg he]
  linarith

theorem Budget.apply {τ T k K μ width D κ ε t : ℝ}
    (h : Budget τ T k K μ width D κ ε) (ht : T/2 ≤ t) (hhi : t ≤ 2*T)
    (hT : 0 < T) (hk : 0 < k) (hK : 0 < K) (hμ : 0 < μ) (he : 0 ≤ ε)
    (hD : 0 ≤ D) (hw : 0 ≤ width) :
    width*ε < t*κ/20 ∧ t + width*ε ≤ 3*T ∧
      cost k K (t+width*ε) κ (D*ε) < μ*(t/2)*κ := by
  have hn := h.radius
  have w := h.width_bound
  have f : t + width*ε ≤ 3*T := by nlinarith [h.small]
  refine ⟨w.trans_le (by nlinarith),f,?_⟩
  exact (cost_le hk hK.le (add_nonneg ((by positivity : 0 ≤ T/2).trans ht) (mul_nonneg hw he))
    f hn.le (mul_nonneg hD he) le_rfl).trans_lt (h.curvature.trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hμ.le) hn.le))

end
end Cusp.FullClock

#print axioms Cusp.FullClock.choose_budget
