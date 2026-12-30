import MHDFourCusp.TiltedChartWell

/-!
# Uniform price of the angular test

After dividing out ε^52, the angular contribution has a finite constant
term. The terms carrying one and two factors of the tilt vanish with the
amplitude. The lower bound on the flat lifetime comes from its actual
contact and the entrance floor, not from a prescribed stopping time.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.History
open Cusp FullSchur Set Filter Topology

def wellThreshold (i : Family) (c k K D : ℝ) : ℝ :=
  max 1 (8 * fastFactor i * (1 + 2*584*D*loss k K) / (clockFactor i*c))

theorem wellThreshold_pos (i : Family) (c k K D : ℝ) : 0 < wellThreshold i c k K D :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The same estimate holds even if the flat chart and its compact
cell are chosen only after the amplitude. -/
theorem well_threshold (i : Family) {c k K D b : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hK : 0 < K) (hD : 0 ≤ D) (hb : wellThreshold i c k K D ≤ b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ 0 < ε*b ∧ ε*b ≤ 1/12 ∧ 584*(D*ε^52) ≤ K ∧
      ∀ {Y : Type*} [TopologicalSpace Y] (flat : History Y i ε),
      (∀ y, c*ε^51 ≤ flat.J 0 y) →
      wellCost ((51/49)*ε^50) (ε*b) k K (D*ε^52) <
        (clockFactor i*ε/2)*(flat.T/2)*(ε*b) := by
  have hb' := (wellThreshold_pos i c k K D).trans_le hb
  have hf := fastFactor_pos i
  have ht := clockFactor_pos i
  let price := fun x : ℝ => 2 * ((K*loss k K)*(9*(51/49)*b)^2*x^50 +
    2*(584*D*loss k K)*(9*(51/49)*b)*x^51 + 584*D*loss k K)
  have limit : fastFactor i * price 0 < clockFactor i*c*b/4 := by
    have large := (div_le_iff₀ (mul_pos ht hc)).mp ((le_max_right _ _).trans hb)
    have pos : 0 ≤ fastFactor i * (584*D*loss k K) := by unfold loss; positivity
    norm_num [price]
    linarith only [large,pos,hf]
  have small : ∀ᶠ x : ℝ in 𝓝 0, fastFactor i * price x < clockFactor i*c*b/4 :=
    (show ContinuousAt (fun x => fastFactor i * price x) 0 by unfold price; fun_prop).eventually_lt
      continuousAt_const limit
  have tilt : ∀ᶠ x : ℝ in 𝓝 0, x*b < 1/12 :=
    (show ContinuousAt (fun x => x*b) 0 by fun_prop).eventually_lt continuousAt_const (by norm_num)
  have mixed : ∀ᶠ x : ℝ in 𝓝 0, 584*(D*x^52) < K :=
    (show ContinuousAt (fun x => 584*(D*x^52)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hK)
  filter_upwards [self_mem_nhdsWithin,((small.and tilt).and mixed).filter_mono nhdsWithin_le_nhds]
    with ε he test
  have he' : 0 < ε := he
  refine ⟨he',mul_pos he' hb',test.1.2.le,test.2.le,?_⟩
  intro Y inst flat floor
  obtain ⟨y,_,cap⟩ := flat.last.contact
  have low := (floor y).trans (cap 0 ⟨le_rfl,flat.positive⟩).2.2
  rw [sub_zero] at low
  apply lt_of_mul_lt_mul_left _ hf.le
  calc
    _ = (fastFactor i * price ε)*ε^52 := by unfold price wellCost; ring
    _ < (clockFactor i*c*b/4)*ε^52 :=
      mul_lt_mul_of_pos_right test.1.1 (pow_pos he' 52)
    _ = (clockFactor i*ε*b/4)*(c*ε^51) := by ring
    _ ≤ (clockFactor i*ε*b/4)*(fastFactor i*ε*flat.T) :=
      mul_le_mul_of_nonneg_left low (by positivity)
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Top.Joint.History
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.History.well_threshold
