import MHDFourCusp.TiltedJointClock

/-!
# An open reserve in the compression estimate
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology

/-- The absolute error in the initial compression is allowed to have
order ε. This permits fixing the pressure row throughout an open set
of backgrounds. Both inequalities refer to the same physical rate. -/
structure RateMargin (i : Family) (ε K G : ℝ) : Prop where
  face : (K+1)*ε^2 ≤ i.k/2*ε
  tilted : ((1+G)*K + G*i.k)*ε^2 + 2*ε^5 ≤ (3/1000:ℝ)*i.k*ε

theorem RateMargin.weak {i : Family} {ε K G : ℝ} (h : RateMargin i ε K G) (he : 0 < ε) :
    ((1+G)*K + G*i.k)*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε := by
  linarith only [h.tilted,pow_pos he 5]

theorem rate_room (i : Family) (G : ℝ) (hG : 0 ≤ G) :
    ∃ a > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : ℝ, K*ε ≤ a → RateMargin i ε K G := by
  have hk := i.k_pos
  let a := i.k/1000/(1+G)
  have a₀ : 0 < a := by dsimp [a]; positivity
  have eq : (1+G)*a = i.k/1000 := mul_div_cancel₀ _ (by linarith : 1+G ≠ 0)
  have le : a ≤ i.k/1000 := by
    rw [← eq]
    exact le_mul_of_one_le_left a₀.le (by linarith)
  have ev : ∀ᶠ ε : ℝ in 𝓝 0, (a+ε < i.k/2) ∧
      (1+G)*a+G*i.k*ε + 2*ε^4 < (3/1000:ℝ)*i.k := by
    exact ((show ContinuousAt (fun x => a+x) 0 by fun_prop).eventually_lt
      continuousAt_const (by linarith only [le,hk])).and
      ((show ContinuousAt (fun x => (1+G)*a+G*i.k*x + 2*x^4) 0 by fun_prop).eventually_lt
        continuousAt_const (by norm_num; linarith only [eq,hk]))
  refine ⟨a,a₀,?_⟩
  filter_upwards [self_mem_nhdsWithin,ev.filter_mono nhdsWithin_le_nhds] with ε he h
  change 0 < ε at he
  intro K hK
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hK he.le,mul_lt_mul_of_pos_right h.1 he]
  · linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ 1+G)) he.le,
      mul_lt_mul_of_pos_right h.2 he]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.RateMargin.weak
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.rate_room
