import FriedrichsCommuteTimeSpace
import FriedrichsJointDerivative
import FriedrichsSpatialTerms

namespace Cusp.LocalConstruction
open Set Strip Filter
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 1400000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [CompleteSpace E] in
theorem contDiffOn_cylinderAxisCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) {n : WithTop ℕ∞} (v : Fin 3 → X → E) (hv : ∀ j, ContDiffOn ℝ n (v j) S) :
    ContDiffOn ℝ n (fun x => cylinderAxisCLM (fun j => v j x)) S := by
  unfold cylinderAxisCLM
  refine ContDiffOn.sum (fun j _ => ?_)
  exact ((ContinuousLinearMap.smulRightL ℝ (Point 2) E
    (ContinuousLinearMap.proj j)).contDiff).comp_contDiffOn (hv j)

omit [CompleteSpace E] in
theorem contDiffOn_timeSpaceCLM {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set Z) {n : WithTop ℕ∞} (a : Z → E) (D : Z → X →L[ℝ] E)
    (ha : ContDiffOn ℝ n a S) (hD : ContDiffOn ℝ n D S) :
    ContDiffOn ℝ n (fun z => timeSpaceCLM (a z) (D z)) S := by
  unfold timeSpaceCLM
  exact (((ContinuousLinearMap.smulRightL ℝ (ℝ × X) E
    (ContinuousLinearMap.fst ℝ ℝ X)).contDiff).comp_contDiffOn ha).add
      (hD.clm_comp contDiffOn_const)

/-- Spatial jet identities and the time equation imply smoothness in
all variables. The time derivatives are again smooth functions of
finitely many spatial jets. -/
theorem space_jet_time_smooth
    (s : Set ℝ) (hs : IsOpen s) (hconv : Convex ℝ s) (t₀ : ℝ) (ht₀ : t₀ ∈ s)
    (P : List (Fin 3) → ℝ × Point 2 → E)
    (A : SpatialTerm E)
    (hP : ∀ α, ContinuousOn (P α) (s ×ˢ univ))
    (hX : ∀ α t, t ∈ s → ∀ x,
      HasFDerivAt (fun y => P α (t,y)) (cylinderAxisCLM (fun j => P (α++[j]) (t,x))) x)
    (hT : ∀ t ∈ s, ∀ x, HasDerivAt (fun w => P [] (w,x)) (A.eval P (t,x)) t) :
    ∀ α, ContDiffOn ℝ ∞ (P α) (s ×ˢ univ) := by
  let S : Set (ℝ × Point 2) := s ×ˢ univ
  have hS : IsOpen S := hs.prod isOpen_univ
  let Q := fun α => (A.iter α).eval P
  have hQC (α : List (Fin 3)) : ContinuousOn (Q α) S :=
    (A.iter α).eval_continuousOn P hP
  have hQX (α : List (Fin 3)) (t : ℝ) (ht : t ∈ s) (x : Point 2) :
      HasFDerivAt (fun y => Q α (t,y)) (cylinderAxisCLM (fun j => Q (α++[j]) (t,x))) x := by
    have h := (A.iter α).eval_spatial_derivative (fun α y => P α (t,y)) x (fun β => hX β t ht x)
    simpa only [Q,SpatialTerm.iter_append,SpatialTerm.iter] using h
  have hQT (α : List (Fin 3)) : ∀ t ∈ s, ∀ x, HasDerivAt (fun w => P α (w,x)) (Q α (t,x)) t := by
    induction α using List.reverseRecOn with
    | nil => exact hT
    | append_singleton α j ih =>
      let D := fun (z : ℝ × Point 2) => cylinderAxisCLM (fun k => P (α++[k]) z)
      let b := fun (z : ℝ × Point 2) => cylinderAxisCLM (fun k => Q (α++[k]) z)
      have hbc : ContinuousOn b S :=
        contDiffOn_zero.mp (contDiffOn_cylinderAxisCLM S _ (fun k => contDiffOn_zero.mpr (hQC (α++[k]))))
      have h := derivative_time_of_spatial_derivative s hs hconv t₀ ht₀ (P α) (Q α) D b
        (hQC α) hbc ih (hX α) (hQX α)
      intro t ht x
      have h' := ((ContinuousLinearMap.apply ℝ E (ax j)).hasFDerivAt.comp_hasDerivAt t (h t ht x))
      have he (v : Fin 3 → E) : cylinderAxisCLM v (ax j) = v j := by simp [Pi.single_apply,ite_smul]
      simpa only [D,b,ContinuousLinearMap.apply_apply,Function.comp_def,he] using h'
  let D := fun α (z : ℝ × Point 2) =>
    timeSpaceCLM (Q α z) (cylinderAxisCLM (fun j => P (α++[j]) z))
  have hder α z (hz : z ∈ S) : HasFDerivAt (P α) (D α z) z :=
    hasFDerivAt_of_time_space s hs (P α) (Q α) _ z hz.1 (hQT α)
      ((hQC α z hz).continuousAt (hS.mem_nhds hz)) (hX α z.1 hz.1 z.2)
  have hdiff (n : ℕ) : ∀ α, ContDiffOn ℝ n (P α) S := by
    induction n with
    | zero => exact fun α => contDiffOn_zero.mpr (hP α)
    | succ n ih =>
      intro α
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hS.uniqueDiffOn]
      refine ⟨fun z hz => (hder α z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
      have hsmooth := contDiffOn_timeSpaceCLM S (Q α) _
        ((A.iter α).eval_contDiffOn P ih) (contDiffOn_cylinderAxisCLM S _ (fun j => ih (α++[j])))
      exact hsmooth.congr (fun z hz =>
        (hder α z hz).hasFDerivWithinAt.fderivWithin (hS.uniqueDiffOn z hz))
  intro α
  exact contDiffOn_infty.mpr (fun n => hdiff n α)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.space_jet_time_smooth
