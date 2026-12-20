import FriedrichsTruncatedData

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain Filter
open scoped ContDiff Topology
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cylinderTruncate_core_jet {R : ℝ} (u : Cylinder3 p q → E) (x : Cylinder3 p q)
    (hx : |x.1| < R) (β : List (Fin 3)) :
    cylinderJet ax β (cylinderTruncate R u) x = cylinderJet ax β u x := by
  let y := cylinderSection x
  have hy : |y 0| < R := hx
  have hc : Continuous (fun y : Point 2 => |y 0|) := (continuous_apply 0).abs
  have hloc : cylinderTruncate R u ∘ cover3 =ᶠ[𝓝 y] u ∘ cover3 := by
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hy] with z hz
    exact cylinderTruncate_inside ((abs_nonneg _).trans_lt hx) u (cover3 z) hz.le
  exact (Cusp.Germ.mixed_eventuallyEq ax β hloc).eq_of_nhds

theorem cylinderTruncate_overlap_jet {R Q : ℝ} (u : Cylinder3 p q → E) (x : Cylinder3 p q)
    (hx : |x.1| < min R Q) (β : List (Fin 3)) :
    cylinderJet ax β (cylinderTruncate R u) x = cylinderJet ax β (cylinderTruncate Q u) x :=
  (cylinderTruncate_core_jet u x (hx.trans_le (min_le_left _ _)) β).trans
    (cylinderTruncate_core_jet u x (hx.trans_le (min_le_right _ _)) β).symm

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderTruncate_overlap_jet
