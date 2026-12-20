import BranchSystem

namespace Cusp.LocalConstruction
open scoped InnerProductSpace
noncomputable section

def euclideanStateForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Cusp.LocalEnergy.Form E := innerSL ℝ

@[simp] theorem euclideanStateForm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v w : E) : euclideanStateForm E v w = ⟪v,w⟫_ℝ := rfl

end
end Cusp.LocalConstruction
