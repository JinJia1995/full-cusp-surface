import FriedrichsCylinderSection
import FriedrichsRemainderNorm

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Reg
open scoped ContDiff ENNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

def cylinderTransportRemainder (j : Fin 3) (α : List (Fin 3))
    (A : E → E →L[ℝ] E) (V : Cylinder3 p q → E) (x : Cylinder3 p q) : E :=
  cylinderJet ax α (fun x => A (V x) (cylinderJet ax [j] V x)) x
    - A (V x) (cylinderJet ax (j::α) V x)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinderTransportRemainder_cover (j : Fin 3) (α : List (Fin 3))
    (A : E → E →L[ℝ] E) (V : Cylinder3 p q → E) (x : Point 2) :
    cylinderTransportRemainder j α A V (cover3 x) =
      remTerm ax α (A ∘ V ∘ cover3) (directional ax j (V ∘ cover3)) x := by
  unfold cylinderTransportRemainder remTerm
  rw [cylinderJet_cover3, cylinderJet_cover3, mixed_cons]
  have he : ((fun y => A (V y) (cylinderJet ax [j] V y)) ∘ cover3) =
      (fun y => (A ∘ V ∘ cover3) y (directional ax j (V ∘ cover3) y)) := by
    funext y
    simp only [Function.comp_apply, cylinderJet_cover3, mixed_cons]
    rfl
  rw [he]
  rfl

theorem measurable_cylinderTransportRemainder (j : Fin 3) (α : List (Fin 3))
    (A : E → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A) (V : Cylinder3 p q → E)
    (hV : ContDiff ℝ ∞ (V ∘ cover3)) :
    Measurable (cylinderTransportRemainder j α A V) := by
  have hv' : Measurable V := by
    have hh := hV.continuous.measurable.comp (measurable_cylinderSection (p := p) (q := q))
    simpa only [Function.comp_def, cover3_cylinderSection] using hh
  have hw : ContDiff ℝ ∞ ((fun x => A (V x) (cylinderJet ax [j] V x)) ∘ cover3) := by
    have he : ((fun x => A (V x) (cylinderJet ax [j] V x)) ∘ cover3) =
        (fun y => (A ∘ V ∘ cover3) y (directional ax j (V ∘ cover3) y)) := by
      funext y
      simp only [Function.comp_apply, cylinderJet_cover3, mixed_cons]
      rfl
    rw [he]
    exact (hA.comp hV).clm_apply ((hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  unfold cylinderTransportRemainder
  have heval : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (measurable_cylinderJet ax α _ hw).sub (heval.measurable.comp
    ((hA.continuous.measurable.comp hv').prodMk (measurable_cylinderJet ax (j::α) V hV)))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderTransportRemainder_cover
#print axioms Cusp.LocalConstruction.measurable_cylinderTransportRemainder
