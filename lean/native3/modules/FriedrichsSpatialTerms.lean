import FriedrichsSpatialJetLimit

namespace Cusp.LocalConstruction
open Set Strip
open scoped ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- A function of finitely many spatial jets, with a smooth outer map. -/
structure SpatialTerm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  word : Fin n → List (Fin 3)
  value : (Fin n → E) → E
  smooth : ContDiff ℝ ∞ value

def SpatialTerm.eval (P : List (Fin 3) → X → E) (A : SpatialTerm E) (x : X) : E :=
  A.value (fun i => P (A.word i) x)

def leftTermMap (n : ℕ) : (Fin (n+n) → E) →L[ℝ] (Fin n → E) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.castAdd n i))

def rightTermMap (n : ℕ) : (Fin (n+n) → E) →L[ℝ] (Fin n → E) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.natAdd n i))

def SpatialTerm.dir (A : SpatialTerm E) (j : Fin 3) : SpatialTerm E where
  n := A.n+A.n
  word := Fin.addCases A.word (fun i => A.word i++[j])
  value := fun x => fderiv ℝ A.value (leftTermMap A.n x) (rightTermMap A.n x)
  smooth := ((contDiff_infty_iff_fderiv.mp A.smooth).2.comp (leftTermMap A.n).contDiff).clm_apply
      (rightTermMap A.n).contDiff

theorem SpatialTerm.eval_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : SpatialTerm E) (P : List (Fin 3) → X → E) {s : Set X} {k : ℕ}
    (hP : ∀ β, ContDiffOn ℝ k (P β) s) :
    ContDiffOn ℝ k (A.eval P) s :=
  (A.smooth.of_le (show (k : WithTop ℕ∞) ≤ ∞ by
    change (↑(k : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn (contDiffOn_pi.mpr (fun i => hP (A.word i)))

theorem SpatialTerm.eval_continuousOn {X : Type*} [TopologicalSpace X]
    (A : SpatialTerm E) (P : List (Fin 3) → X → E) {s : Set X}
    (hP : ∀ β, ContinuousOn (P β) s) : ContinuousOn (A.eval P) s :=
  A.smooth.continuous.comp_continuousOn (continuousOn_pi.mpr (fun i => hP (A.word i)))

theorem SpatialTerm.eval_spatial_derivative
    (A : SpatialTerm E) (P : List (Fin 3) → Point 2 → E) (x : Point 2)
    (hP : ∀ α, HasFDerivAt (P α) (cylinderAxisCLM (fun j => P (α++[j]) x)) x) :
    HasFDerivAt (A.eval P) (cylinderAxisCLM (fun j => (A.dir j).eval P x)) x := by
  let V := fun x i => P (A.word i) x
  let DV := ContinuousLinearMap.pi (fun i => cylinderAxisCLM (fun j => P (A.word i++[j]) x))
  have hv : HasFDerivAt V DV x := hasFDerivAt_pi'.2 (fun i => hP (A.word i))
  have ha := ((A.smooth.differentiable (by simp) (V x)).hasFDerivAt).comp x hv
  convert ha using 1
  rw [← cylinderAxisCLM_eq ((fderiv ℝ A.value (V x)).comp DV)]
  congr 1
  funext j
  have e (i : Fin A.n) :
      cylinderAxisCLM (fun j => P (A.word i++[j]) x) (ax j) = P (A.word i++[j]) x := by
    simp [Pi.single_apply,ite_smul]
  have he (i : Fin A.n) :
      DV (ax j) i = P (A.word i++[j]) x := e i
  simp only [SpatialTerm.eval,SpatialTerm.dir,ContinuousLinearMap.comp_apply,V]
  have hL : leftTermMap A.n (fun i => P (Fin.addCases A.word (fun i => A.word i ++ [j]) i) x) =
      fun i => P (A.word i) x := by
    funext i
    change P (Fin.addCases A.word (fun i => A.word i ++ [j]) (Fin.castAdd A.n i)) x = _
    rw [Fin.addCases_left]
  have hR : rightTermMap A.n (fun i => P (Fin.addCases A.word (fun i => A.word i ++ [j]) i) x) =
      DV (ax j) := by
    funext i
    change P (Fin.addCases A.word (fun i => A.word i ++ [j]) (Fin.natAdd A.n i)) x = _
    rw [Fin.addCases_right,he]
  rw [hL,hR]

def SpatialTerm.iter (A : SpatialTerm E) : List (Fin 3) → SpatialTerm E
  | [] => A
  | j::α => (A.dir j).iter α

theorem SpatialTerm.iter_append (A : SpatialTerm E) (α β : List (Fin 3)) :
    A.iter (α++β) = (A.iter α).iter β := by
  induction α generalizing A with
  | nil => rfl
  | cons j α ih => exact ih (A.dir j)

def transportTerm (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j)) : SpatialTerm E where
  n := 4
  word := Fin.cases [] (fun j => [j])
  value := fun x => -(∑ j : Fin 3, A j (x 0) (x j.succ))
  smooth := by
    apply ContDiff.neg
    apply ContDiff.sum
    intro j _
    exact ((hA j).comp (contDiff_apply ℝ E 0)).clm_apply (contDiff_apply ℝ E j.succ)

theorem transportTerm_eval (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    {X : Type*} (P : List (Fin 3) → X → E) (x : X) :
    (transportTerm A hA).eval P x = -(∑ j : Fin 3, A j (P [] x) (P [j] x)) := by
  simp [transportTerm,SpatialTerm.eval]

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.SpatialTerm.eval_spatial_derivative
