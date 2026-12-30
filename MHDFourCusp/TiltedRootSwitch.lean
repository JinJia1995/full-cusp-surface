import MHDFourCusp.TiltedWindowInverse
import MHDFourCusp.TiltedActualCoreTrace

/-! Switch charts in the cross-section's original tilted clock and
strictly inside a real overlap. Root uniqueness on that overlap gives
equality of germs, including all derivatives needed on the seam. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace
open Cusp Set Filter
open Divergence (dt)
open PressureRows (Chart Eigen label)
open scoped ContDiff Topology

def pulledTime (a : ℝ) (g : Point → ℝ) (z : Point) : ℝ :=
  (Cartesian.time 2 z-a)/(g z)

theorem pulledTime_clockMap (a : ℝ) (g : Point → ℝ)
    (h : ∀ z (r : ℝ), g (z+r • dt) = g z) (z : Point) (hz : g z ≠ 0) :
    pulledTime a g (clockMap a g z) = Cartesian.time 2 z := by
  have ht : Cartesian.time 2 dt = 1 := by simp [dt,Cartesian.time,Cartesian.e]
  have he : g (clockMap a g z) = g z := by
    unfold clockMap
    rw [h,h]
  rw [pulledTime,he,clockMap,map_add,map_add,map_smul,map_smul,ht,smul_eq_mul,
    smul_eq_mul,mul_one,mul_one]
  rw [show Cartesian.time 2 z+Cartesian.time 2 z*(g z-1)+a-a =
    Cartesian.time 2 z*g z by ring,mul_div_cancel_right₀ _ hz]

theorem pulledTime_continuousAt (a : ℝ) {g : Point → ℝ} {z : Point}
    (hg : ContinuousAt g z) (hz : g z ≠ 0) : ContinuousAt (pulledTime a g) z :=
  ((Cartesian.time 2).continuous.continuousAt.sub continuousAt_const).div hg hz

def clockSwitch (clock : Point → ℝ) (b : ℝ) (φ ψ : Point → ℝ) (z : Point) : ℝ :=
  if clock z ≤ b then φ z else ψ z

theorem clockSwitch_left_germ {clock : Point → ℝ} {b : ℝ} {z : Point}
    (hc : ContinuousAt clock z) (hz : clock z < b) (φ ψ : Point → ℝ) :
    clockSwitch clock b φ ψ =ᶠ[𝓝 z] φ := by
  filter_upwards [hc.eventually_lt continuousAt_const hz] with w hw
  exact if_pos hw.le

theorem clockSwitch_right_germ {clock : Point → ℝ} {b : ℝ} {z : Point}
    (hc : ContinuousAt clock z) (hz : b < clock z) (φ ψ : Point → ℝ) :
    clockSwitch clock b φ ψ =ᶠ[𝓝 z] ψ := by
  filter_upwards [continuousAt_const.eventually_lt hc hz] with w hw
  exact if_neg (not_le.mpr hw)

theorem clockSwitch_periodic {clock : Point → ℝ} {b : ℝ} {v : Point}
    {φ ψ : Point → ℝ}
    (hc : Function.Periodic clock v) (hφ : Function.Periodic φ v)
    (hψ : Function.Periodic ψ v) : Function.Periodic (clockSwitch clock b φ ψ) v := by
  intro z
  change (if clock (z+v) ≤ b then φ (z+v) else ψ (z+v)) = _
  rw [hc z,hφ z,hψ z]
  rfl

/-- The old and restarted roots use the same pressure gauge in the
greatest physical field. The selected position can be changed at any
interior cut of this overlap while keeping all pressure-position jets. -/
theorem clockSwitch_overlap_jets {clock : Point → ℝ} {b c : ℝ} {z : Point}
    {u : Divergence.Field} {e : Eigen} {L R φ ψ : Point → ℝ}
    (hφ : ∀ᶠ w in 𝓝 z, φ w ∈ Ioo (L w) (R w) ∧
      Chart.windowPressure u e w (φ w) = label w+c)
    (hψ : ∀ᶠ w in 𝓝 z, ψ w ∈ Ioo (L w) (R w) ∧
      Chart.windowPressure u e w (ψ w) = label w+c)
    (hmono : ∀ᶠ w in 𝓝 z, StrictMonoOn (Chart.windowPressure u e w) (Ioo (L w) (R w))) :
    (clockSwitch clock b φ ψ =ᶠ[𝓝 z] ψ) ∧
    (∀ α : Word, jet α (clockSwitch clock b φ ψ) =ᶠ[𝓝 z] jet α ψ) := by
  have he := Chart.same_window_root_germ hφ hψ hmono
  have hh : clockSwitch clock b φ ψ =ᶠ[𝓝 z] ψ := by
    filter_upwards [he] with w hw
    simp only [clockSwitch,hw,ite_self]
  exact ⟨hh,fun α => jet_congr hh α⟩

end MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace.pulledTime_clockMap
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace.clockSwitch_overlap_jets
