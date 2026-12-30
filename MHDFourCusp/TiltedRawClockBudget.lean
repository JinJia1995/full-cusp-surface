import MHDFourCusp.TiltedRawSignedClock

/-! Keep an explicit reserve in the leading branch ratio after paying
the raw numerator's small critical error. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology

theorem raw_signed_clock_small_amplitude
    {k H L S D₀ : ℝ} (hk : 0 < k) (hH : 0 < H) (hL : 0 ≤ L)
    (hS : 0 ≤ S) (hD : 0 ≤ D₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let km := (499/500:ℝ)*k*ε
      let kp := (501/500:ℝ)*k*ε
      let c := (997/1000:ℝ)*k*ε
      let room := 2*H*ε^50
      let δ := D₀*ε^24
      0 < km ∧ 0 ≤ kp ∧ 0 < c ∧ 0 ≤ δ ∧
      c+S*room+L*Real.sqrt room ≤ km ∧ kp/km ≤ 101/100 ∧
      H*ε^50 < room ∧ room ≤ 1 ∧
      km+δ ≤ (999/1000:ℝ)*k*ε ∧ (1001/1000:ℝ)*k*ε ≤ kp-δ := by
  let f : ℝ → ℝ := fun x => D₀*x^23 + 2*S*H*x^49 + L*Real.sqrt (2*H)*x^24
  have hf : Continuous f := by unfold f; fun_prop
  have hz : f 0 = 0 := by simp [f]
  have hh : ∀ᶠ ε : ℝ in 𝓝[>] 0, f ε < k/1000 :=
    eventually_nhdsWithin_of_eventually_nhds
      (hf.continuousAt.eventually_lt continuousAt_const (by rw [hz]; positivity))
  have U : Continuous (fun ε : ℝ => 2*H*ε^50) := by fun_prop
  have hroom : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2*H*ε^50 < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (U.continuousAt.eventually_lt continuousAt_const (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hh,hroom] with ε he hε hr
  change 0 < ε at he
  dsimp only
  have hks : 0 < k*ε := mul_pos hk he
  have hkm : 0 < (499/500:ℝ)*k*ε := by positivity
  have hd : 0 ≤ D₀*ε^24 := by positivity
  have hs : 0 ≤ S*(2*H*ε^50) := by positivity
  have hL' : 0 ≤ L*Real.sqrt (2*H*ε^50) := by positivity
  have hres := mul_lt_mul_of_pos_right hε he
  have eq : f ε * ε = D₀*ε^24+S*(2*H*ε^50)+L*Real.sqrt (2*H*ε^50) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*H),show ε^50=(ε^25)^2 by ring,
      Real.sqrt_sq (pow_nonneg he.le _)]
    unfold f
    ring
  rw [eq] at hres
  refine ⟨hkm,by positivity,by positivity,hd,?_,?_,?_,hr.le,?_,?_⟩
  · linarith only [hres,hd]
  · apply (div_le_iff₀ hkm).mpr
    nlinarith only [hks]
  · nlinarith only [mul_pos hH (pow_pos he (50:ℕ))]
  · linarith only [hres,hs,hL']
  · linarith only [hres,hs,hL']

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_signed_clock_small_amplitude
