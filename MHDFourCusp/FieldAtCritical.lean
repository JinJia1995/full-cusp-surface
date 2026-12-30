import MHDFourCusp.FieldTransition
import MHDFourCusp.FieldRise

/-!
# The order-one time gap at the critical field
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)
variable {V : ℝ → ℝ} {q b ε K C t u v δ : ℝ} {T : SurfaceData}

theorem Pair.critical (h : Pair V q b₀ ε K C u v) (he : 0 < ε) :
    |u-v-sigma V q b₀| ≤ K*ε := by
  have g := h.gap
  rw [difference_eq,sub_self,zero_mul,zero_add,← mul_sub,abs_mul,abs_of_pos he] at g
  apply le_of_mul_le_mul_left _ he
  linarith only [g]

theorem Transition.at_critical (tr : Transition V q b₀ ε K C T t)
    (per : ∀ i, TorusPeriodic (T i)) (reg : ∀ i, Continuous (T i))
    (he : 0 < ε) (cut : 2*K*ε < δ) (hd : 0 < δ) :
    (δ ≤ -sigma V q b₀ → Earlier T 1 (-1) (-sigma V q b₀ / 2)) ∧
    (δ ≤ sigma V q b₀ → Earlier T (-1) 1 (sigma V q b₀ / 2)) := by
  constructor
  · intro hs
    refine earlier per reg ⟨.rightFast,rfl⟩ ⟨.rightSlow,rfl⟩ (half_pos (hd.trans_le hs)) ?_
    intro i j hi hj y z
    linarith only [cut,hs,(abs_le.mp ((tr.pairs i j hi hj y z).critical he)).2]
  · intro hs
    refine earlier per reg ⟨.rightSlow,rfl⟩ ⟨.rightFast,rfl⟩ (half_pos (hd.trans_le hs)) ?_
    intro i j hi hj y z
    linarith only [cut,hs,(abs_le.mp ((tr.pairs j i hj hi z y).critical he)).1]

theorem Earlier.weaken {r s a b : ℝ} (order : Earlier T r s b) (h : a ≤ b) :
    Earlier T r s a := by
  obtain ⟨u,v,hu,hv,uv,lt⟩ := order
  exact ⟨u,v,hu,hv,uv,h.trans_lt lt⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Pair.critical
#print axioms MHDFourCusp.MHD.General.SingleBump.Transition.at_critical
#print axioms MHDFourCusp.MHD.General.SingleBump.Earlier.weaken
