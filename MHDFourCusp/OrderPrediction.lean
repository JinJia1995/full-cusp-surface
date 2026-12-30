import MHDFourCusp.OrderPairJets
import MHDFourCusp.GeneralTiming
import MHDFourCusp.GeneralControl

/-!
# The time correction and the position shift for the prescribed profiles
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

theorem Layout.test_family (s : Schedule) :
    InitialTest (background 1) (l.datumFamily s) a (targets s) :=
  l.initial _ _ (targets_band s)

def Layout.predict (s : Schedule) := timingData one_mem_fields (l.test_family s)

def Layout.shift (s : Schedule) (i : Family) : ℝ := (l.predict s i).σ

theorem Layout.leading (s : Schedule) (i : Family) :
    (l.predict s i).k = 1/targets s i ∧ (l.predict s i).τ = targets s i ∧
      (l.predict s i).c = i.c ∧ (l.predict s i).ξ = a i := by
  unfold predict
  refine ⟨(timingData_k _ _ i).trans (l.rate_eq _ _ (targets_band s) i),rfl,c_one i,?_⟩
  rw [timingData_ξ,projection,datumFamily,l.zero_profile,map_zero,mul_zero,mul_zero,add_zero]

theorem Layout.shift_formula (s : Schedule) (i : Family) :
    l.shift s i = targets s i * B 1 (l.datumFamily s) i (a i) +
      targets s i ^ 2 * Q 1 (l.datumFamily s) i (a i) := rfl

theorem Layout.shift_continuous (i : Family) : Continuous fun s => l.shift s i :=
  (timing_continuous (b := fun _ : Schedule => 1) (a := fun _ => a)
    (fun _ => one_mem_fields) continuous_const l.supported l.test_family l.jets i).2.2.1

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.test_family
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.leading
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.shift_formula
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.shift_continuous
