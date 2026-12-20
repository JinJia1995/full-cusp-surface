import FriedrichsRepoPrincipalJet
import FriedrichsRepoSourceLp

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Reg
open scoped ContDiff
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Exact L² split of a differentiated transport source at the approximate
state. Its principal term uses the actual order-alpha unsmoothed jet;
the remainder separates the known high derivative of the profile. -/
theorem repo_transport_term_split
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f u : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3)) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (α : List (Fin 3)) (hJ : ∀ β, β.length ≤ α.length → MemLp (cylinderJet ax β u) 2 volume)
    (j : Fin 3) (hF : MemLp (cylinderJet ax (j::α) f) 2 volume)
    (A : E → E →L[ℝ] E) (B : ℝ) (hB : ∀ y, ‖A y‖ ≤ B)
    (V : Cylinder3 p q → E)
    (hV : V = fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i)
        ((hJ [] (by simp)).toLp (cylinderJet ax [] u)) x)
    (hA : AEStronglyMeasurable (A ∘ V) volume)
    (hR : MemLp (cylinderTransportRemainder j α A V) 2 volume)
    (hT : MemLp (cylinderJet ax α (fun x => A (V x) (cylinderJet ax [j] V x))) 2 volume) :
    hT.toLp _ =
      coefficientLp (A ∘ V) hA (Filter.Eventually.of_forall fun x => hB (V x))
        (repoDerivativeCLM hr i hp hq (ax j) ((hJ α le_rfl).toLp (cylinderJet ax α u))) +
      (coefficientLp (A ∘ V) hA (Filter.Eventually.of_forall fun x => hB (V x)) (hF.toLp _) +
        hR.toLp _) := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let U := (hJ [] (by simp)).toLp (cylinderJet ax [] u)
  let W := (hJ α le_rfl).toLp (cylinderJet ax α u)
  let g := coveredKernel k U
  let dW := repoDerivativeCLM hr i hp hq (ax j) W
  let F := hF.toLp (cylinderJet ax (j::α) f)
  let R := hR.toLp (cylinderTransportRemainder j α A V)
  let C := coefficientLp (A ∘ V) hA (Filter.Eventually.of_forall fun x => hB (V x))
  have hg : ContDiff ℝ ∞ (g ∘ cover3) :=
    coveredKernel_contDiff (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
      (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (Lp.memLp U)
  have he (x : Cylinder3 p q) : cylinderJet ax (j::α) V x =
      cylinderJet ax (j::α) f x + cylinderJet ax (j::α) g x := by
    rw [hV]
    exact cylinderJet_add _ f g hf hg x
  have hd : (⇑dW : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax (j::α) g :=
    repoDerivativeCLM_on_actual_jet hr i hp hq u hu α hJ j
  apply Lp.ext
  change (⇑(hT.toLp _) : Cylinder3 p q → E) =ᵐ[volume] ⇑(C dW + (C F + R))
  filter_upwards [hT.coeFn_toLp, Lp.coeFn_add (C dW) (C F + R), Lp.coeFn_add (C F) R,
    coefficientLp_ae (A ∘ V) hA (Filter.Eventually.of_forall fun x => hB (V x)) dW,
    coefficientLp_ae (A ∘ V) hA (Filter.Eventually.of_forall fun x => hB (V x)) F,
    hd, hF.coeFn_toLp, hR.coeFn_toLp] with x htx hp hq' hcx hcf hdx hfx hrx
  rw [htx, hp, Pi.add_apply, hq', Pi.add_apply, hcx, hcf, hdx, hfx, hrx]
  change _ = A (V x) (cylinderJet ax (j::α) g x) +
    (A (V x) (cylinderJet ax (j::α) f x) + cylinderTransportRemainder j α A V x)
  unfold cylinderTransportRemainder
  rw [he, map_add]
  abel

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_transport_term_split
