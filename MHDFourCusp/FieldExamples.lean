import MHDFourCusp.FieldNumbers
import MHDFourCusp.FieldApplication

/-!
# Two explicit linear drifts with opposite order
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Bump (ψ q)
open MeasureTheory
open MHDFourCusp.Cauchy (SurfaceData)

variable {T : SurfaceData} {b ε K C H t : ℝ}

theorem drift_mem (he : ε ∈ Ioo (0:ℝ) (1/1000)) :
    b₀+530/10000*ε ∈ fields ∧ b₀+534/10000*ε ∈ fields := by
  have h : (10246/10000 : ℝ) ≤ Real.sqrt (21/20) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have lo := critical_mem.1
  have hi := critical_bounds.2
  unfold fields
  constructor <;> constructor <;> linarith only [he.1,he.2,h,lo,hi]

def Explicit (b ε K C H : ℝ) (T : SurfaceData) (t : ℝ) : Prop :=
  Orders ψ q b ε K C (1/50000) H T t ∧
  (b = b₀ → Earlier T 1 (-1) H) ∧
  (b ≤ b₀+530/10000*ε → Earlier T 1 (-1) (1/50000/(32*Bump.m))) ∧
  (b₀+534/10000*ε ≤ b → Earlier T (-1) 1 (1/50000/(32*Bump.m)))

theorem explicit_orders (he : 0 < ε) (o : Orders ψ q b ε K C (1/50000) H T t) :
    Explicit b ε K C H T t := by
  refine ⟨o,?_,?_,?_⟩
  · rintro rfl
    exact bump_earlier o
  · intro lt
    apply o.1.drift_fast
    unfold center
    linarith only [mul_le_mul_of_nonneg_right displacement_interval.1 he.le,lt,he]
  · intro lt
    apply o.1.drift_slow
    unfold center
    linarith only [mul_le_mul_of_nonneg_right displacement_interval.2 he.le,lt,he]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.drift_mem
#print axioms MHDFourCusp.MHD.General.SingleBump.explicit_orders
