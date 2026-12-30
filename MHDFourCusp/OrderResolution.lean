import MHDFourCusp.OrderPrediction
import MHDFourCusp.GeneralOrdering

/-!
# One amplitude threshold for the time and longitudinal separations
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

variable {I : Family → Set ℝ} {a : Family → ℝ} {i j : Family} {x : ℝ}
variable (l : Layout I a)

def Layout.place (s : Schedule) (i : Family) : ℝ := i.c * l.shift s i + a i

theorem Layout.place_continuous (i : Family) : Continuous fun s => l.place s i :=
  (continuous_const.mul (l.shift_continuous i)).add continuous_const

/-- A single threshold must resolve all comparisons on the compact box.
The cost C is the coefficient of the time error, 3 C that of position. -/
structure Layout.Resolved (s : Schedule) (C δ ε : ℝ) : Prop where
  small : ε ∈ Ioo (0:ℝ) 1
  times : ∀ i j, ε * (l.shift s i - l.shift s j + 2*C*ε) < δ/2
  sites : ∀ i j, ε * (l.place s i - l.place s j + 2*(3*C)*ε) < 1/30

theorem Layout.resolve (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s, l.Resolved s C δ ε := by
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j s,
      ε * (l.shift s i - l.shift s j + 2*C*ε) < δ/2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    apply uniform_lt (continuous_fst.mul
      ((((l.shift_continuous i).sub (l.shift_continuous j)).comp continuous_snd).add
        (continuous_const.mul continuous_fst))) continuous_const
    intro s
    simpa only [zero_mul] using half_pos hd
  have hx : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j s,
      ε * (l.place s i - l.place s j + 2*(3*C)*ε) < 1/30 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    apply uniform_lt (continuous_fst.mul
      ((((l.place_continuous i).sub (l.place_continuous j)).comp continuous_snd).add
        (continuous_const.mul continuous_fst))) continuous_const
    intro s
    norm_num
  filter_upwards [ht,hx,Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε t x he s
  exact ⟨he,fun i j => t i j s,fun i j => x i j s⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.place_continuous
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.resolve
