import MHDFourCusp.FieldPair
import MHDFourCusp.FieldExtrema

/-!
# The entire fast pair versus the entire slow pair
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)

variable {V : ℝ → ℝ} {q b ε K C L t : ℝ} {T : SurfaceData}

/-- In the two strict regions, the branch extrema are separated.
Inside the remaining band we make no assertion about the order. -/
structure Transition (V : ℝ → ℝ) (q b ε K C : ℝ) (T : SurfaceData) (t : ℝ) : Prop where
  pairs : ∀ i j : Family, i.branch = 1 → j.branch = -1 → ∀ y z,
    Pair V q b ε K C (T i y) (T j z)
  equality : ∀ i j : Family, i.branch = 1 → j.branch = -1 → ∀ y z,
    T i y = T j z → |b-center V q ε| ≤ C*ε^2
  fast : C*ε^2 < center V q ε-b → Earlier T 1 (-1) ((center V q ε-b)/(32*strength V q*ε))
  slow : C*ε^2 < b-center V q ε → Earlier T (-1) 1 ((b-center V q ε)/(32*strength V q*ε))
  first : ∀ i y, t = T i y →
    (C*ε^2 < center V q ε-b → i.branch = 1) ∧
    (C*ε^2 < b-center V q ε → i.branch = -1)

theorem transition (hm : 0 < strength V q) (he : 0 < ε) (hc : 0 < C)
    (per : ∀ i, TorusPeriodic (T i)) (reg : ∀ i, Continuous (T i))
    (pairs : ∀ i j : Family, i.branch = 1 → j.branch = -1 → ∀ y z,
      Pair V q b ε K C (T i y) (T j z))
    (low : ∀ i y, t ≤ T i y) : Transition V q b ε K C T t := by
  refine ⟨pairs,fun i j hi hj y z => (pairs i j hi hj y z).coincidence hm he hc,?_,?_,?_⟩
  · intro lt
    exact earlier per reg ⟨.rightFast,rfl⟩ ⟨.rightSlow,rfl⟩
      (div_pos (lt_trans (by positivity) lt) (by positivity))
      (fun i j hi hj y z => (pairs i j hi hj y z).fast lt)
  · intro lt
    exact earlier per reg ⟨.rightSlow,rfl⟩ ⟨.rightFast,rfl⟩
      (div_pos (lt_trans (by positivity) lt) (by positivity))
      (fun i j hi hj y z => (pairs j i hj hi z y).slow lt)
  · intro i y hi
    constructor
    · intro h
      refine i.branch_cases.resolve_right fun hs => ?_
      have lt := (pairs .rightFast i rfl hs 0 y).fast_lt hm he hc h
      exact (not_lt_of_ge (low .rightFast 0)) (lt.trans_eq hi.symm)
    · intro h
      refine i.branch_cases.resolve_left fun hf => ?_
      have lt := (pairs i .rightSlow hf rfl y 0).slow_lt hm he hc h
      exact (not_lt_of_ge (low .rightSlow 0)) (lt.trans_eq hi.symm)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.transition
