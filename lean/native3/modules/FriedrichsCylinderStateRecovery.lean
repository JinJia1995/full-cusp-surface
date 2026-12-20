import FriedrichsPatchedSixEnergy
import FriedrichsPatchedState
import FriedrichsPhysicalLow

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain Metric
open scoped ContDiff Topology
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [CompleteSpace E]

omit [SecondCountableTopology E] [CompleteSpace E] in
theorem cylinder_slice_space_deriv {a : ℝ} (U : ℝ × Cylinder3 p q → E)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)) (Ioo (-a) a ×ˢ univ))
    (t : ℝ) (ht : t ∈ Ioo (-a) a) :
    ContDiff ℝ ∞ ((fun x => U (t,x)) ∘ cover3) ∧
    ∀ y : Point 2, ∀ j : Fin 3,
      fderiv ℝ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)) (t,y) (0,ax j) =
        cylinderJet ax [j] (fun x => U (t,x)) (cover3 y) := by
  let g := fun z : ℝ × Point 2 => U (z.1,cover3 z.2)
  let i := fun y : Point 2 => (t,y)
  have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  refine ⟨contDiffOn_univ.mp (hU.comp hi.contDiffOn (fun y _ => ⟨ht,mem_univ _⟩)),?_⟩
  intro y j
  have hm : (t,y) ∈ Ioo (-a) a ×ˢ (univ : Set (Point 2)) := ⟨ht,mem_univ _⟩
  have hg : HasFDerivAt g (fderiv ℝ g (t,y)) (t,y) :=
    ((hU _ hm).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hm)).differentiableAt (by simp) |>.hasFDerivAt
  have hd : HasFDerivAt i (ContinuousLinearMap.inr ℝ ℝ (Point 2)) y := by
    simpa only [ContinuousLinearMap.inr] using (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
  rw [cylinderJet_cover3]
  change _ = fderiv ℝ (g ∘ i) y (ax j)
  rw [(hg.comp y hd).fderiv]
  rfl

omit [Fact (0 < p)] [Fact (0 < q)] [SecondCountableTopology E] [CompleteSpace E] in
theorem cylinder_slice_time_deriv {a : ℝ} (U : ℝ × Cylinder3 p q → E)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)) (Ioo (-a) a ×ˢ univ))
    (t : ℝ) (ht : t ∈ Ioo (-a) a) (y : Point 2) :
    HasDerivAt (fun v => U (v,cover3 y))
      (fderiv ℝ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)) (t,y) (1,0)) t := by
  let g := fun z : ℝ × Point 2 => U (z.1,cover3 z.2)
  have hm : (t,y) ∈ Ioo (-a) a ×ˢ (univ : Set (Point 2)) := ⟨ht,mem_univ _⟩
  have hg : HasFDerivAt g (fderiv ℝ g (t,y)) (t,y) :=
    ((hU _ hm).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hm)).differentiableAt (by simp) |>.hasFDerivAt
  exact hg.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

theorem cylinder_full_first_jet_bound
    (T F : ℝ) (hT : 0 ≤ T) (hF : 0 ≤ F) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (u f : Cylinder3 p q → E),
      ContDiff ℝ ∞ (u ∘ cover3) → ContDiff ℝ ∞ (f ∘ cover3) →
      (∀ j : Fin 3, ∀ x, ‖cylinderJet ax [j] f x‖ ≤ F) →
      Integrable (trueSixDensity (fun x => u x - f x)) →
      (∫ x, trueSixDensity (fun y => u y - f y) x) ≤ T →
      ∀ j : Fin 3, ∀ x, ‖cylinderJet ax [j] u x‖ ≤ G := by
  obtain ⟨C,hC,hEst⟩ := repo_physical_low_from_six (p := p) (q := q) (E := E)
  refine ⟨C * Real.sqrt T + F,add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hF,?_⟩
  intro u f hu hf hFb hI hBound j x
  let w := fun y => u y - f y
  have hw : ContDiff ℝ ∞ (w ∘ cover3) := hu.sub hf
  have hLp (β : List (Fin 3)) (hb : β.length ≤ 6) := trueSix_memLp w hw hI β hb
  let J (β : List (Fin 3)) : L2Cylinder p q E :=
    if hb : β.length ≤ 6 then (hLp β hb).toLp (cylinderJet ax β w) else 0
  have hRep (β : List (Fin 3)) (hb : β.length ≤ 6) :
      (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β w := by
    simp only [J,dif_pos hb]
    exact (hLp β hb).coeFn_toLp
  have hsum : (∑ β ∈ StripNorm.words (Fin 3) 6, ‖J β‖^2) ≤ T :=
    ((trueSixDensity_of_rep J hRep).2).symm.trans_le hBound
  have hj (β : List (Fin 3)) (hb : β.length ≤ 6) : ‖J β‖^2 ≤ T :=
    (Finset.single_le_sum (f := fun β => ‖J β‖^2) (fun _ _ => sq_nonneg _)
      (StripNorm.mem_words.mpr hb)).trans hsum
  have he : cylinderJet ax [j] u x = cylinderJet ax [j] w x + cylinderJet ax [j] f x := by
    have hu' : (fun y => w y + f y) = u := by funext y; exact sub_add_cancel _ _
    rw [← hu']
    exact cylinderJet_add [j] w f hw hf x
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (hEst w hw J T hT hRep hj [j] (by simp) x) (hFb j x))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_full_first_jet_bound

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain Metric
open scoped ContDiff Topology
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [CompleteSpace E]

/-- Recover the original PDE on a uniform strip from the six-jet
bound and the positive distance of the initial values to the region
where the coefficient extension was changed. -/
theorem cylinder_recover_original
    (A' A : Fin 3 → E → E →L[ℝ] E) (K : Fin 3 → ℝ) (hK : ∀ j, 0 ≤ K j)
    (hA' : ∀ j u, ‖A' j u‖ ≤ K j) (H : Set E) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (hA : ∀ j, EqOn (A' j) (A j) (thickening δ H))
    (f : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (T F : ℝ) (hT : 0 ≤ T) (hF : 0 ≤ F) (hFb : ∀ j : Fin 3, ∀ x, ‖cylinderJet ax [j] f x‖ ≤ F) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < a ∧
      ∀ U : ℝ × Cylinder3 p q → E,
        let s := Ioo (-a) a
        let g := fun z : ℝ × Point 2 => U (z.1,cover3 z.2)
        ContDiffOn ℝ ∞ g (s ×ˢ univ) →
        (∀ x, U (0,x) ∈ H) →
        (∀ t ∈ s, Integrable (trueSixDensity (fun x => U (t,x) - f x)) ∧
          (∫ x, trueSixDensity (fun y => U (t,y) - f y) x) ≤ T) →
        (∀ t ∈ s, ∀ y : Point 2, fderiv ℝ g (t,y) (1,0) +
          ∑ j : Fin 3, A' j (g (t,y)) (fderiv ℝ g (t,y) (0,ax j)) = 0) →
        (∀ t ∈ Icc (-ρ) ρ, ∀ x, U (t,x) ∈ cthickening (δ/2) H) ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ y : Point 2, fderiv ℝ g (t,y) (1,0) +
          ∑ j : Fin 3, A j (g (t,y)) (fderiv ℝ g (t,y) (0,ax j)) = 0) := by
  obtain ⟨G,hG,hGrad⟩ := cylinder_full_first_jet_bound (p := p) (q := q) (E := E) T F hT hF
  let V := ∑ j : Fin 3, K j * G
  have hV : 0 ≤ V := Finset.sum_nonneg (fun j _ => mul_nonneg (hK j) hG)
  let ρ := min (a/2) (δ/(4*(V+1)))
  have hρ : 0 < ρ := lt_min (by positivity) (div_pos hδ (by positivity))
  have hρ' : ρ < a := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨ρ,hρ,hρ',?_⟩
  intro U s g hU hU₀ hE hPDE
  have hs₀ : (0:ℝ) ∈ s := ⟨by linarith,ha⟩
  have hsmall (t : ℝ) (ht : t ∈ Icc (-ρ) ρ) : V * ‖t-0‖ < δ/2 := by
    rw [sub_zero,Real.norm_eq_abs]
    have ht' : |t| ≤ ρ := abs_le.mpr ht
    have hρ'' : ρ ≤ δ/(4*(V+1)) := min_le_right _ _
    calc
      V * |t| ≤ (V+1) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (V+1) * (δ/(4*(V+1))) := mul_le_mul_of_nonneg_left (ht'.trans hρ'') (by positivity)
      _ = δ/4 := by field_simp [show V+1 ≠ 0 by positivity]; ring
      _ < δ/2 := by linarith
  have hsub : Icc (-ρ) ρ ⊆ s := Icc_subset_Ioo (by linarith) hρ'
  let d := fun j t => cylinderJet ax [j] (fun x => U (t,x))
  have hB (j : Fin 3) (t : ℝ) (ht : t ∈ s) (x : Cylinder3 p q) :
      ‖d j t x‖ ≤ G :=
    hGrad _ f (cylinder_slice_space_deriv U hU t ht).1 hf hFb (hE t ht).1 (hE t ht).2 j x
  have hTime (t : ℝ) (ht : t ∈ s) (x : Cylinder3 p q) :
      HasDerivWithinAt (fun v => U (v,x)) (-(∑ j, A' j (U (t,x)) (d j t x))) s t := by
    let y := cylinderSection x
    have hy := cover3_cylinderSection x
    have h := cylinder_slice_time_deriv U hU t ht y
    have hp := hPDE t ht y
    simp only [g,cylinder_slice_space_deriv U hU t ht |>.2] at hp
    rw [hy] at hp
    have he : fderiv ℝ g (t,y) (1,0) = -(∑ j, A' j (U (t,x)) (d j t x)) := eq_neg_of_add_eq_zero_left hp
    rw [hy] at h
    exact (he ▸ h).hasDerivWithinAt
  have hA₀ (j : Fin 3) : EqOn (A' j) (A j) (thickening (δ/2) H) :=
    (hA j).mono (thickening_mono (by linarith) _)
  have hMem (t : ℝ) (ht : t ∈ Icc (-ρ) ρ) (x : Cylinder3 p q) :
      U (t,x) ∈ thickening (δ/2) H :=
    (patched_solution_recovers_original A' A (fun t x => U (t,x)) d (convex_Ioo _ _)
      hs₀ (hsub ht) hU₀ hA₀ K (fun _ => G) hK hA' hB hTime (hsmall t ht) x).1
  refine ⟨fun t ht x => thickening_subset_cthickening _ _ (hMem t ht x),?_⟩
  intro t ht y
  have he (j : Fin 3) : A' j (g (t,y)) = A j (g (t,y)) := hA₀ j (hMem t ht (cover3 y))
  simpa only [he] using hPDE t (hsub ht) y

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_recover_original
