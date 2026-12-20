import FriedrichsRepoJetBalance

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Reg
open scoped ContDiff NNReal
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Rewrites the derivative given by the actual six-jet evolution into
the exact principal part plus the actual radius-uniform residual. -/
theorem repo_balanced_actual_jet_derivative
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f u : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (α : List (Fin 3)) (W : List (Fin 3) → ℝ → L2Cylinder p q E) (t : ℝ)
    (hW : ∀ β, β.length ≤ α.length → (⇑(W β t) : Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax β u)
    (V : Cylinder3 p q → E) (hV : V = fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) U x)
    (hVs : ContDiff ℝ ∞ (V ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (hAm : ∀ j, AEStronglyMeasurable (A j ∘ V) volume)
    (K : Fin 3 → ℝ≥0) (hK : ∀ j y, ‖A j y‖ ≤ K j)
    (hF : ∀ j, MemLp (cylinderJet ax (j::α) f) 2 volume)
    (hR : ∀ j, MemLp (cylinderTransportRemainder j α (A j) V) 2 volume)
    (hG : MemLp (cylinderJet ax α (fun x => ∑ j : Fin 3, A j (V x) (cylinderJet ax [j] V x))) 2 volume)
    (hD : HasDerivAt (W α) (-repoKernelCLM hr i hp hq (hG.toLp _)) t) :
    let P := fun j => coefficientLp (A j ∘ V) (hAm j)
        (Filter.Eventually.of_forall fun x => hK j (V x))
        (repoDerivativeCLM hr i hp hq (ax j) (W α t))
    let R := fun j => coefficientLp (A j ∘ V) (hAm j)
        (Filter.Eventually.of_forall fun x => hK j (V x)) ((hF j).toLp _) + (hR j).toLp _
    HasDerivAt (W α) (-(∑ j, repoKernelCLM hr i hp hq (P j)) +
      -(∑ j, repoKernelCLM hr i hp hq (R j))) t := by
  intro P R
  let J := repoKernelCLM hr i hp hq (E := E)
  let g := coveredKernel (Cusp.Cartesian.kernel hr i) U
  have hg : ContDiff ℝ ∞ (g ∘ cover3) := coveredKernel_contDiff
    (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
    (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (Lp.memLp U)
  have hLp β hβ : MemLp (cylinderJet ax β u) 2 volume :=
    MemLp.ae_eq (hW β hβ) (Lp.memLp (W β t))
  have hJet β hβ : (hLp β hβ).toLp (cylinderJet ax β u) = W β t :=
    Lp.ext ((hLp β hβ).coeFn_toLp.trans (hW β hβ).symm)
  have hU0 : U = W [] t := by
    apply Lp.ext
    have h0 (x : Cylinder3 p q) : u x = cylinderJet ax [] u x :=
      (congrArg u (cover3_cylinderSection x)).symm
    filter_upwards [hU, hW [] (by simp)] with x hx hy
    exact hx.trans ((h0 x).trans hy.symm)
  have hSplit (j : Fin 3) :
      (⇑(P j + R j) : Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax α (fun x => A j (V x) (cylinderJet ax [j] V x)) := by
    let Dj := repoDerivativeCLM hr i hp hq (ax j) (W α t)
    let F := (hF j).toLp (cylinderJet ax (j::α) f)
    let Rj := (hR j).toLp (cylinderTransportRemainder j α (A j) V)
    let Cj := coefficientLp (A j ∘ V) (hAm j) (Filter.Eventually.of_forall fun x => hK j (V x))
    have heq : (⇑Dj : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax (j::α) g := by
      have he := repoDerivativeCLM_on_actual_jet hr i hp hq u hu α hLp j
      rw [hJet α le_rfl, hJet [] (by simp), ← hU0] at he
      exact he
    change (⇑(Cj Dj + (Cj F + Rj)) : Cylinder3 p q → E) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add (Cj Dj) (Cj F + Rj), Lp.coeFn_add (Cj F) Rj,
      coefficientLp_ae (A j ∘ V) (hAm j) (Filter.Eventually.of_forall fun x => hK j (V x)) Dj,
      coefficientLp_ae (A j ∘ V) (hAm j) (Filter.Eventually.of_forall fun x => hK j (V x)) F,
      heq, (hF j).coeFn_toLp, (hR j).coeFn_toLp] with x hpa hra hpv hfv hd hfval hrval
    rw [hpa, Pi.add_apply, hra, Pi.add_apply, hpv, hfv, hd, hfval, hrval]
    change A j (V x) (cylinderJet ax (j::α) g x) + (A j (V x) (cylinderJet ax (j::α) f x) +
      cylinderTransportRemainder j α (A j) V x) = _
    have he : cylinderJet ax (j::α) V x =
        cylinderJet ax (j::α) f x + cylinderJet ax (j::α) g x := by
      rw [hV]
      exact cylinderJet_add _ f g hf hg x
    unfold cylinderTransportRemainder
    rw [he, map_add]
    abel
  have hsource := differentiated_source_sum_split V hVs A hAs α P R hSplit hG
  have he : -J (hG.toLp _) = -(∑ j, J (P j)) + -(∑ j, J (R j)) := by
    rw [hsource, map_add, map_sum, map_sum, neg_add]
  change HasDerivAt (W α) (-J (hG.toLp _)) t at hD
  rw [he] at hD
  exact hD

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_balanced_actual_jet_derivative
