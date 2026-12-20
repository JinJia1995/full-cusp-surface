import FriedrichsJointDerivative
import FriedrichsSpatialJetLimit

namespace Cusp.LocalConstruction
open Set Filter Strip
open scoped ContDiff Topology
noncomputable section
variable {p q : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem continuous_cover3 : Continuous (cover3 (p := p) (q := q)) :=
  (continuous_apply 0).prodMk
    (((AddCircle.continuous_mk' (p := p)).comp (continuous_apply 1)).prodMk
      ((AddCircle.continuous_mk' (p := q)).comp (continuous_apply 2)))

@[simp] theorem cylinderAxisCLM_axis (v : Fin 3 → E) (j : Fin 3) :
    cylinderAxisCLM v (ax j) = v j := by simp [Pi.single_apply,ite_smul]

theorem cylinder_limit_C1
    (s : Set ℝ) (hs : IsOpen s)
    (F : ℝ × Cylinder3 p q → E) (a : ℝ × Cylinder3 p q → E)
    (P : Fin 3 → ℝ × Cylinder3 p q → E)
    (ha : ContinuousOn a (s ×ˢ univ)) (hP : ∀ j, ContinuousOn (P j) (s ×ˢ univ))
    (ht : ∀ t ∈ s, ∀ x, HasDerivAt (fun u => F (u,x)) (a (t,x)) t)
    (hx : ∀ t ∈ s, ∀ z : Point 2, HasFDerivAt (fun y => F (t,cover3 y))
      (cylinderAxisCLM (fun j => P j (t,cover3 z))) z) :
    let g := fun (z : ℝ × Point 2) => F (z.1,cover3 z.2)
    let d := fun (z : ℝ × Point 2) =>
      timeSpaceCLM (a (z.1,cover3 z.2)) (cylinderAxisCLM (fun j => P j (z.1,cover3 z.2)))
    ContDiffOn ℝ 1 g (s ×ˢ univ) ∧
      ∀ z ∈ s ×ˢ univ, HasFDerivAt g (d z) z := by
  dsimp only
  let g := fun (z : ℝ × Point 2) => F (z.1,cover3 z.2)
  let G : ℝ × Point 2 → ℝ × Cylinder3 p q := fun z => (z.1,cover3 z.2)
  let d := fun (z : ℝ × Point 2) =>
    timeSpaceCLM (a (G z)) (cylinderAxisCLM (fun j => P j (G z)))
  let S : Set (ℝ × Point 2) := s ×ˢ univ
  have hS : IsOpen S := hs.prod isOpen_univ
  have hG : Continuous G := continuous_fst.prodMk (continuous_cover3.comp continuous_snd)
  have hmaps : MapsTo G S (s ×ˢ univ) := fun z hz => ⟨hz.1,mem_univ _⟩
  have hac : ContinuousOn (a ∘ G) S := ha.comp hG.continuousOn hmaps
  have hPc (j : Fin 3) : ContinuousOn (P j ∘ G) S := (hP j).comp hG.continuousOn hmaps
  have H (z : ℝ × Point 2) (hz : z ∈ S) : HasFDerivAt g (d z) z :=
    hasFDerivAt_of_time_space s hs g (a ∘ G) _ z hz.1 (fun t ht' x => ht t ht' (cover3 x))
      ((hac z hz).continuousAt (hS.mem_nhds hz)) (hx z.1 hz.1 z.2)
  refine ⟨?_,H⟩
  have hdc : ContinuousOn d S := by
    have he : ContinuousOn (fun z => cylinderAxisCLM (fun j => P j (G z))) S := by
      unfold cylinderAxisCLM
      refine continuousOn_finset_sum _ (fun j _ => ?_)
      exact ((ContinuousLinearMap.smulRightL ℝ (Point 2) E
        (ContinuousLinearMap.proj j)).continuous.comp_continuousOn (hPc j))
    unfold d timeSpaceCLM
    exact (((ContinuousLinearMap.smulRightL ℝ (ℝ × Point 2) E
      (ContinuousLinearMap.fst ℝ ℝ (Point 2))).continuous).comp_continuousOn hac).add
      (he.clm_comp continuousOn_const)
  change ContDiffOn ℝ ((0 : WithTop ℕ∞)+1) g S
  apply (contDiffOn_succ_iff_fderivWithin hS.uniqueDiffOn).2
  refine ⟨fun z hz => (H z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply contDiffOn_zero.2
  exact hdc.congr (fun z hz => (H z hz).hasFDerivWithinAt.fderivWithin (hS.uniqueDiffOn z hz))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_limit_C1
