import MHDFourCusp.FieldComparison

/-!
# Strict order and the possible first families
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MHDFourCusp.Cauchy (SurfaceData)

variable {V : ℝ → ℝ} {b q ε K m α β u v t : ℝ} {T : SurfaceData}

theorem GapEstimate.fast_lt (g : GapEstimate b m ε K α β u v)
    (hm : 0 < m) (he : 0 < ε) (hk : 0 < K) (h : 32*m*K*ε < b₀-b) : u < v :=
  sub_pos.mp ((div_pos (lt_trans (by positivity) h) (by positivity)).trans (g.fast h))

theorem GapEstimate.slow_lt (g : GapEstimate b m ε K α β u v)
    (hm : 0 < m) (he : 0 < ε) (hk : 0 < K) (h : 32*m*K*ε < b-b₀) : v < u :=
  sub_pos.mp ((div_pos (lt_trans (by positivity) h) (by positivity)).trans (g.slow h))

/-- Every actual equality, even at just two angles, imposes both of
these restrictions on the field and the time coefficients. -/
theorem GapEstimate.coincidence (g : GapEstimate b m ε K α β u v)
    (hm : 0 < m) (he : 0 < ε) (hk : 0 < K) (eq : u = v) :
    |b-b₀| ≤ 32*m*K*ε ∧ |difference b m + ε*(α-β)| ≤ K*ε^2 := by
  refine ⟨abs_sub_le_iff.mpr ⟨le_of_not_gt fun h => ?_,le_of_not_gt fun h => ?_⟩,?_⟩
  · exact (g.slow_lt hm he hk h).ne eq.symm
  · exact (g.fast_lt hm he hk h).ne eq
  · simpa only [eq,sub_self,mul_zero,zero_sub,abs_neg] using g.second

def First (b m ε K : ℝ) (T : SurfaceData) (t : ℝ) : Prop :=
  ∀ i y, t = T i y →
    (32*m*K*ε < b₀-b → i.branch = 1) ∧ (32*m*K*ε < b-b₀ → i.branch = -1)

theorem BranchGaps.first (g : BranchGaps b q ε K V T)
    (hm : 0 < strength V q) (he : 0 < ε) (hk : 0 < K)
    (hl : ∀ i y, t ≤ T i y) : First b (strength V q) ε K T t := by
  intro i y hi
  constructor
  · intro h
    refine i.branch_cases.resolve_right fun hs => ?_
    have lt := (g .rightFast i rfl hs 0 y).fast_lt hm he hk h
    exact (not_lt_of_ge (hl .rightFast 0)) (lt.trans_eq hi.symm)
  · intro h
    refine i.branch_cases.resolve_left fun hf => ?_
    have lt := (g i .rightSlow hf rfl y 0).slow_lt hm he hk h
    exact (not_lt_of_ge (hl .rightSlow 0)) (lt.trans_eq hi.symm)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.GapEstimate.fast_lt
#print axioms MHDFourCusp.MHD.General.SingleBump.GapEstimate.slow_lt
#print axioms MHDFourCusp.MHD.General.SingleBump.GapEstimate.coincidence
#print axioms MHDFourCusp.MHD.General.SingleBump.BranchGaps.first
