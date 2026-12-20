import FriedrichsSmoothedLow
import FriedrichsRepoSourceLp

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain
open scoped ContDiff
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem integral_sq_of_aeJet (W : L2Cylinder p q E) (v : Cylinder3 p q → E)
    (h : (⇑W : Cylinder3 p q → E) =ᵐ[volume] v) :
    (∫ x, ‖v x‖^2) = ‖W‖^2 := by
  have he : (fun x => ‖W x‖^2) =ᵐ[volume] fun x => ‖v x‖^2 :=
    h.fun_comp (fun x => ‖x‖^2)
  rw [← integral_congr_ae he, ← real_inner_self_eq_norm_sq,
    MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (real_inner_self_eq_norm_sq (W x)).symm)

/-- The actual L² jet bounds control the low derivatives of the actual
smoothed state. The background contributes only its known low sup norms. -/
theorem repo_actual_state_low :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {r : ℝ} (hr : 0 < r) (i : ℕ), r ≤ p/2 → r ≤ q/2 →
      ∀ (f u : Cylinder3 p q → E), ContDiff ℝ ∞ (f ∘ cover3) → ContDiff ℝ ∞ (u ∘ cover3) →
      ∀ (U : L2Cylinder p q E), ((⇑U : Cylinder3 p q → E) =ᵐ[volume] u) →
      ∀ (W : List (Fin 3) → L2Cylinder p q E) (M F : ℝ), 0 ≤ M →
      (∀ β, β.length ≤ 6 → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u) →
      (∀ β, β.length ≤ 6 → ‖W β‖^2 ≤ M) →
      (∀ β, β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ F) →
      ∀ β : List (Fin 3), β.length ≤ 3 → ∀ x : Cylinder3 p q,
        ‖cylinderJet ax β (fun y => f y + coveredKernel (Cusp.Cartesian.kernel hr i) U y) x‖ ≤
          F + C * Real.sqrt M := by
  obtain ⟨C,hC,hLow⟩ := repoKernel_low_from_six (p := p) (q := q) (E := E)
  refine ⟨C,hC,?_⟩
  intro r hr i hp hq f u hf hu U hU W M F hM hW hE hF β hβ x
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let g := coveredKernel k U
  have hg : ContDiff ℝ ∞ (g ∘ cover3) :=
    coveredKernel_contDiff (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
      (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (Lp.memLp U)
  let J := fun a => cylinderJet ax a u
  have hJL (a : List (Fin 3)) (ha : a.length ≤ 6) : MemLp (J a) 2 volume :=
    MemLp.ae_eq (hW a ha) (Lp.memLp (W a))
  have hJE (a : List (Fin 3)) (ha : a.length ≤ 6) : (∫ y, ‖J a y‖^2) ≤ M :=
    (integral_sq_of_aeJet (W a) (J a) (hW a ha)).trans_le (hE a ha)
  have h0 (x : Cylinder3 p q) : u x = J [] x := (congrArg u (cover3_cylinderSection x)).symm
  have hup : g = coveredKernel k (J []) := by
    funext z
    have hs := repoKernel_tsupport_cell hr i hp hq
    exact coveredKernel_congr k (fun a hx => image_eq_zero_of_nmem_tsupport (fun ha => hx (hs ha)))
      _ _ (hU.trans (Filter.Eventually.of_forall h0)) z
  change ‖cylinderJet ax β (fun y => f y + g y) x‖ ≤ _
  rw [cylinderJet_add β f g hf hg x]
  refine (norm_add_le _ _).trans (add_le_add (hF β hβ x) ?_)
  obtain ⟨z,rfl⟩ : ∃ z, cover3 z = x := ⟨cylinderSection x, cover3_cylinderSection x⟩
  rw [hup,cylinderJet_cover3]
  exact hLow hr i hp hq u hu J M hM hJL (fun a _ y => cylinderJet_cover3 ax a u y)
    hJE z β hβ

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_actual_state_low
