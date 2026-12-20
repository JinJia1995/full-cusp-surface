import CartesianCusp

/-!
# Blowup at the terminal spatial position

The Lipschitz bound gives |p-X(t)| ≤ Lp (T-t) by taking the limit
in the later time. Thus the fixed point p lies in the tube for all
times sufficiently close to T. The lower cusp estimate there tends
to infinity even when the center of the tube is moving.
-/
namespace Cusp.Cartesian
open Set Filter StripNorm
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
  {t₀ T ε m M Lp p : ℝ} {X : ℝ → ℝ} {F : ℝ → ℝ → E}

theorem fixed_blowup (hT : t₀ < T) (hε : 0 < ε) (hm : 0 < m)
    (bounds : CuspBounds t₀ T ε m M X F)
    (lip : ∀ t ∈ Ico t₀ T, ∀ u ∈ Ico t₀ T, |X t-X u| ≤ Lp*|t-u|)
    (lim : Tendsto X (𝓝[<] T) (𝓝 p)) :
    (∀ᶠ t in 𝓝[<] T, m/(T-t + (Lp*(T-t))^((2:ℝ)/3)) ≤ ‖F t p‖) ∧
    Tendsto (fun t => ‖F t p‖) (𝓝[<] T) atTop := by
  have clock : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have offset (t : ℝ) (ht : t ∈ Ico t₀ T) : |p-X t| ≤ Lp*(T-t) := by
    have h : |p-X t| ≤ Lp*|T-t| :=
      le_of_tendsto_of_tendsto (lim.sub_const (X t)).abs
        ((clock.sub_const t).abs.const_mul Lp)
        ((eventually_mem_set.mpr (Ico_mem_nhdsLT hT)).mono fun u hu => lip u hu t ht)
    rwa [abs_of_pos (sub_pos.mpr ht.2)] at h
  have close : Tendsto (fun t => |p-X t|) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self,abs_zero] using ((tendsto_const_nhds (x := p)).sub lim).abs
  have lower : ∀ᶠ t in 𝓝[<] T, m/(T-t + (Lp*(T-t))^((2:ℝ)/3)) ≤ ‖F t p‖ := by
    filter_upwards [Ico_mem_nhdsLT hT,close.eventually (gt_mem_nhds hε)] with t ht hp
    refine le_trans ?_ (bounds t ht p hp.le).1
    exact div_le_div_of_nonneg_left hm.le
      (add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2) (Real.rpow_nonneg (abs_nonneg _) _))
      (add_le_add_left (Real.rpow_le_rpow (abs_nonneg _) (offset t ht)
        (by norm_num : (0:ℝ) ≤ 2/3)) _)
  have dt : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub clock
  have den : Tendsto (fun t => T-t + (Lp*(T-t))^((2:ℝ)/3)) (𝓝[<] T) (𝓝 0) := by
    simpa only [mul_zero,Real.zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0),add_zero] using
      dt.add ((dt.const_mul Lp).rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 2/3)))
  refine ⟨lower,tendsto_atTop.mpr ?_⟩
  intro C
  have small := den.const_mul C
  rw [mul_zero] at small
  filter_upwards [Ico_mem_nhdsLT hT,lower,small.eventually (gt_mem_nhds hm)] with t ht lo hc
  have pos : 0 < T-t + (Lp*(T-t))^((2:ℝ)/3) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2)
      (Real.rpow_nonneg ((abs_nonneg _).trans (offset t ht)) _)
  exact ((le_div_iff₀ pos).mpr hc.le).trans lo

end Cusp.Cartesian
