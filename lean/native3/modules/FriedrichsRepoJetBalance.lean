import FriedrichsRepoTransportSplit
import FriedrichsRepoActualJets

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Reg
open scoped ContDiff
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem lp_sum_representative {I : Type*} (s : Finset I)
    (F : I → L2Cylinder p q E) (G : I → Cylinder3 p q → E)
    (h : ∀ j ∈ s, (⇑(F j) : Cylinder3 p q → E) =ᵐ[volume] G j) :
    (⇑(∑ j ∈ s, F j) : Cylinder3 p q → E) =ᵐ[volume] fun x => ∑ j ∈ s, G j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero E 2 (volume : Measure (Cylinder3 p q)))
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (F j) (∑ k ∈ s, F k), h j (Finset.mem_insert_self _ _),
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk))] with x hx h1 h2
    exact hx.trans (by rw [Pi.add_apply, h1, h2])

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Assemble the full differentiated source, after each directional
term was identified as a principal term plus a lower-order source. -/
theorem differentiated_source_sum_split
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ ∞ (V ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (α : List (Fin 3))
    (P R : Fin 3 → L2Cylinder p q E)
    (hSplit : ∀ j, (⇑(P j + R j) : Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax α (fun x => A j (V x) (cylinderJet ax [j] V x)))
    (hG : MemLp (cylinderJet ax α (fun x => ∑ j : Fin 3, A j (V x) (cylinderJet ax [j] V x))) 2 volume) :
    hG.toLp _ = (∑ j, P j) + ∑ j, R j := by
  let T := fun j (x : Cylinder3 p q) => A j (V x) (cylinderJet ax [j] V x)
  have hT (j : Fin 3) : ContDiff ℝ ∞ (T j ∘ cover3) := by
    have he : (T j ∘ cover3) = (fun z => (A j ∘ V ∘ cover3) z (mixed ax [j] (V ∘ cover3) z)) := by
      funext z
      exact congrArg (A j (V (cover3 z))) (cylinderJet_cover3 ax [j] V z)
    rw [he]
    exact ((hA j).comp hV).clm_apply (Cusp.Composition.smooth ax [j] hV)
  have he (x : Cylinder3 p q) : cylinderJet ax α (fun x => ∑ j, T j x) x =
      ∑ j, cylinderJet ax α (T j) x := by
    change mixed ax α ((fun x => ∑ j, T j x) ∘ cover3) (cylinderSection x) =
      ∑ j, mixed ax α (T j ∘ cover3) (cylinderSection x)
    have hfun : ((fun x => ∑ j, T j x) ∘ cover3) = ∑ j : Fin 3, T j ∘ cover3 := by
      funext z
      simp only [Function.comp_apply, Finset.sum_apply]
    rw [hfun]
    exact (mixed_sum_local ax α Finset.univ (fun j => (hT j).contDiffAt)).2
  rw [← Finset.sum_add_distrib]
  apply Lp.ext
  exact hG.coeFn_toLp.trans ((Filter.EventuallyEq.of_eq (funext he)).trans
    (lp_sum_representative Finset.univ (fun j => P j + R j)
      (fun j => cylinderJet ax α (T j)) (fun j _ => hSplit j)).symm)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.differentiated_source_sum_split
