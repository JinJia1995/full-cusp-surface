import FriedrichsJetJointContinuity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

namespace Cusp.LocalConstruction
open Set Strip Filter Cusp.Chain
open scoped ContDiff Topology
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

def cylinderAxisCLM (v : Fin 3 → E) : Point 2 →L[ℝ] E :=
  ∑ j : Fin 3, (ContinuousLinearMap.proj j : Point 2 →L[ℝ] ℝ).smulRight (v j)

omit [CompleteSpace E] in
@[simp] theorem cylinderAxisCLM_apply (v : Fin 3 → E) (d : Point 2) :
    cylinderAxisCLM v d = ∑ j : Fin 3, d j • v j := by simp [cylinderAxisCLM]

omit [CompleteSpace E] in
theorem cylinderAxisCLM_eq (L : Point 2 →L[ℝ] E) :
    cylinderAxisCLM (fun j => L (ax j)) = L := by
  ext d
  simp only [cylinderAxisCLM_apply, ← map_smul, ← map_sum]
  apply congrArg L
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp [mul_ite]

omit [CompleteSpace E] in
theorem cylinderAxisCLM_bound (v w : Fin 3 → E) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ j, ‖v j - w j‖ ≤ M) : ‖cylinderAxisCLM v - cylinderAxisCLM w‖ ≤ 3*M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro d
  simp only [ContinuousLinearMap.sub_apply, cylinderAxisCLM_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 3, ‖d‖*M := Finset.sum_le_sum (fun j _ => by rw [norm_smul]; exact mul_le_mul (norm_le_pi_norm d j) (h j) (norm_nonneg _) (norm_nonneg _))
    _ = 3*M*‖d‖ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

omit [CompleteSpace E] in
/-- Identify each spatial derivative of the limit by taking the
uniform limit of the three coordinate entries of the derivative. -/
theorem cylinderJet_limit_hasFDerivAt_spatial {X : Type*} (s : Set X)
    (u : ℕ → X → Cylinder3 p q → E)
    (hU : ∀ i t, t ∈ s → ContDiff ℝ ∞ (u i t ∘ cover3))
    (P : List (Fin 3) → X × Cylinder3 p q → E)
    (hP : ∀ β, TendstoUniformlyOn (fun i (z : X × Cylinder3 p q) => cylinderJet ax β (u i z.1) z.2)
      (P β) atTop (s ×ˢ univ)) (α : List (Fin 3)) (t : X) (ht : t ∈ s) (z : Point 2) :
    HasFDerivAt (fun y => P α (t,cover3 y))
      (cylinderAxisCLM (fun j => P (α++[j]) (t,cover3 z))) z := by
  let f := fun i (z : Point 2) => cylinderJet ax α (u i t) (cover3 z)
  let F := fun (z : Point 2) => P α (t,cover3 z)
  let D := fun i (z : Point 2) => cylinderAxisCLM (fun j => cylinderJet ax (α++[j]) (u i t) (cover3 z))
  let DP := fun (z : Point 2) => cylinderAxisCLM (fun j => P (α++[j]) (t,cover3 z))
  have hd (i : ℕ) (y : Point 2) (_ : y ∈ (univ : Set (Point 2))) : HasFDerivAt (f i) (D i y) y := by
    have h := (cylinderJet_comp_cover_smooth ax α (u i t) (hU i t ht)).differentiable (by simp) y
    have he (j : Fin 3) :
        fderiv ℝ (f i) y (ax j) = cylinderJet ax (α++[j]) (u i t) (cover3 y) := by
      have he₁ : cylinderJet ax α (u i t) ∘ cover3 = mixed ax α (u i t ∘ cover3) :=
        funext (cylinderJet_cover3 ax α _)
      rw [cylinderJet_cover3,Embedding.mixed_append,← he₁]
      rfl
    have H : D i y = fderiv ℝ (f i) y := by
      simp only [D,← he,cylinderAxisCLM_eq]
    rw [H]
    exact h.hasFDerivAt
  have hDU : TendstoUniformlyOn D DP atTop (univ : Set (Point 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hsmall : 0 < ε/4 := by positivity
    have he : ∀ᶠ i : ℕ in atTop, ∀ j : Fin 3, ∀ w ∈ s ×ˢ (univ : Set (Cylinder3 p q)),
      dist (P (α++[j]) w) (cylinderJet ax (α++[j]) (u i w.1) w.2) < ε/4 :=
      Filter.eventually_all.mpr (fun j => Metric.tendstoUniformlyOn_iff.mp (hP (α++[j])) _ hsmall)
    filter_upwards [he] with i hi y _
    rw [dist_comm,dist_eq_norm]
    refine (cylinderAxisCLM_bound _ _ _ hsmall.le (fun j => ?_)).trans_lt (by linarith)
    have h := hi j (t,cover3 y) ⟨ht,mem_univ _⟩
    rw [dist_comm,dist_eq_norm] at h
    exact h.le
  have hf (y : Point 2) (_ : y ∈ (univ : Set (Point 2))) : Tendsto (fun i => f i y) atTop (𝓝 (F y)) :=
    (hP α).tendsto_at ⟨ht,mem_univ _⟩
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hDU.tendstoLocallyUniformlyOn hd hf (mem_univ z)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderJet_limit_hasFDerivAt_spatial
