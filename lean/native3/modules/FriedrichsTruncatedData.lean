import FriedrichsCompactDataJets
import FriedrichsTimeExtension

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Filter
open scoped ContDiff Topology
noncomputable section
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

def dataBump : ContDiffBump (0:ℝ) :=
  { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

def cylinderTruncate (R : ℝ) (u : Cylinder3 p q → E) (x : Cylinder3 p q) : E :=
  dataBump (x.1/R) • u x

omit [Fact (0 < p)] [Fact (0 < q)] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinderTruncate_smooth (R : ℝ) (u : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) : ContDiff ℝ ∞ (cylinderTruncate R u ∘ cover3) := by
  change ContDiff ℝ ∞ (fun z : Point 2 => dataBump (z 0/R) • u (cover3 z))
  exact (dataBump.contDiff.comp ((contDiff_apply ℝ ℝ 0).div_const R)).smul hu

omit [Fact (0 < p)] [Fact (0 < q)] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinderTruncate_inside {R : ℝ} (hR : 0 < R) (u : Cylinder3 p q → E)
    (x : Cylinder3 p q) (hx : |x.1| ≤ R) : cylinderTruncate R u x = u x := by
  have h : x.1/R ∈ Metric.closedBall (0:ℝ) dataBump.rIn := by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hR]
    exact (div_le_iff₀ hR).2 (by simpa [dataBump] using hx)
  rw [cylinderTruncate,dataBump.one_of_mem_closedBall h,one_smul]

omit [Fact (0 < p)] [Fact (0 < q)] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinderTruncate_outside {R : ℝ} (hR : 0 < R) (u : Cylinder3 p q → E)
    (x : Cylinder3 p q) (hx : 2*R ≤ |x.1|) : cylinderTruncate R u x = 0 := by
  have h : dataBump.rOut ≤ dist (x.1/R) 0 := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hR]
    exact (le_div_iff₀ hR).2 (by simpa [dataBump] using hx)
  rw [cylinderTruncate,dataBump.zero_of_le_dist h,zero_smul]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinderTruncate_all_jet_memLp {R : ℝ} (hR : 0 < R) (u : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) (α : List (Fin 3)) :
    MemLp (cylinderJet ax α (cylinderTruncate R u)) 2 volume :=
  compact_longitudinal_jet_memLp _ (cylinderTruncate_smooth R u hu) (2*R)
    (fun x hx => cylinderTruncate_outside hR u x hx.le) α

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderTruncate_all_jet_memLp
