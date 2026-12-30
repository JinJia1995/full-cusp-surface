import MHDFourCusp.FieldAtCritical

/-!
# Fixed fields, linear drifts, and the order at b₀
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

/-- One margin δ works in all three comparisons. The first two bounds
grow like 1/ε. The remaining four bounds are independent of ε. -/
structure Regimes (V : ℝ → ℝ) (q b ε K C δ : ℝ) (T : SurfaceData) (t : ℝ)
    : Prop extends Transition V q b ε K C T t where
  fixed_fast : δ ≤ b₀-b → Earlier T 1 (-1) (δ/(32*strength V q*ε))
  fixed_slow : δ ≤ b-b₀ → Earlier T (-1) 1 (δ/(32*strength V q*ε))
  drift_fast : δ*ε ≤ center V q ε-b → Earlier T 1 (-1) (δ/(32*strength V q))
  drift_slow : δ*ε ≤ b-center V q ε → Earlier T (-1) 1 (δ/(32*strength V q))
  critical_fast : b = b₀ → δ ≤ -sigma V q b₀ → Earlier T 1 (-1) (-sigma V q b₀ / 2)
  critical_slow : b = b₀ → δ ≤ sigma V q b₀ → Earlier T (-1) 1 (sigma V q b₀ / 2)

theorem regimes (hm : 0 < strength V q) (he : 0 < ε) (hd : 0 < δ)
    (fixed : 32*strength V q*K*ε < δ) (drift : C*ε < δ) (cut : 2*K*ε < δ)
    (per : ∀ i, TorusPeriodic (T i)) (reg : ∀ i, Continuous (T i))
    (g : BranchGaps b q ε K V T) (tr : Transition V q b ε K C T t) :
    Regimes V q b ε K C δ T t := by
  have ht := mul_lt_mul_of_pos_right drift he
  rw [mul_assoc,← sq] at ht
  have d : 0 < 32*strength V q*ε := by positivity
  have e : δ/(32*strength V q) = δ*ε/(32*strength V q*ε) :=
    (mul_div_mul_right _ _ he.ne').symm
  refine ⟨tr,?_,?_,?_,?_,?_,?_⟩
  · intro h
    refine earlier per reg ⟨.rightFast,rfl⟩ ⟨.rightSlow,rfl⟩ (div_pos hd d) ?_
    exact fun i j hi hj y z => (div_le_div_of_nonneg_right h d.le).trans_lt
      ((g i j hi hj y z).fast (fixed.trans_le h))
  · intro h
    refine earlier per reg ⟨.rightSlow,rfl⟩ ⟨.rightFast,rfl⟩ (div_pos hd d) ?_
    exact fun i j hi hj y z => (div_le_div_of_nonneg_right h d.le).trans_lt
      ((g j i hj hi z y).slow (fixed.trans_le h))
  · exact fun h => (tr.fast (ht.trans_le h)).weaken (e.trans_le
      (div_le_div_of_nonneg_right h d.le))
  · exact fun h => (tr.slow (ht.trans_le h)).weaken (e.trans_le
      (div_le_div_of_nonneg_right h d.le))
  · rintro rfl
    exact (tr.at_critical per reg he cut hd).1
  · rintro rfl
    exact (tr.at_critical per reg he cut hd).2

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.regimes
