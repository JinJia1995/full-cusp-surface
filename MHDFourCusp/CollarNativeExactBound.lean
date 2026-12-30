/- Preserve the uniform high-jet bound through the existing Friedrichs
limit, using the upstream exact-smooth proof. -/
import FriedrichsRepoFixedAllJets
import FriedrichsRepoAllJetLimits
import FriedrichsRepoLimitDerivatives
import FriedrichsCylinderLimitC1
import FriedrichsLimitClass
import FriedrichsSmoothBootstrap

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 1900
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [ProperSpace E]
  [SecondCountableTopology (E →L[ℝ] E)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "sw" => StripNorm.words (Fin 3) 6

open Filter
open scoped Topology
set_option maxHeartbeats 1650000

theorem repo_exact_smooth_cylinder_solution_with_bound
    (hr : 0 < r) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume) (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j z, ‖A j z‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B) (K₀ L₀ : ℝ≥0)
    (hK₀ : ∀ y, ‖B y‖ ≤ K₀) (hL₀ : LipschitzWith L₀ B)
    (B₀ : E →L[ℝ] E) (hsupp : HasCompactSupport (fun y => B y - B₀))
    {c : ℝ} (hc : 0 < c) (hCo : ∀ y v, c * ‖v‖^2 ≤ ⟪B y v,v⟫_ℝ)
    (hBS : ∀ y v w, ⟪B y v,w⟫_ℝ = ⟪v,B y w⟫_ℝ)
    (hBA : ∀ j y v w, ⟪(B y).comp (A j y) v,w⟫_ℝ = ⟪v,(B y).comp (A j y) w⟫_ℝ)
    (hF : ∀ β, β ≠ [] → MemLp (cylinderJet ax β f) 2 volume)
    (hFb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β, β.length ≤ n → ∀ x, ‖cylinderJet ax β f x‖ ≤ C)
    (u₀ : Cylinder3 p q → E) (hu₀ : ContDiff ℝ ∞ (u₀ ∘ cover3))
    (hJ₀ : ∀ α, MemLp (cylinderJet ax α u₀) 2 volume)
    (v₀ : L2Cylinder p q E) (hv₀ : (⇑v₀ : Cylinder3 p q → E) =ᵐ[volume] u₀)
    {T : ℝ} (hT₀ : 0 ≤ T)
    {τ : ℝ} (hτ : 0 < τ) (U : ℕ → ℝ → L2Cylinder p q E)
    (hU₀ : ∀ s : ℕ, U s 0 = v₀ ∧
      ∀ t ∈ Ioo (-τ) τ, ‖U s t‖ ≤ 1+T ∧
        HasDerivAt (U s) (repoApproximateRhs hr s hp hq f hf A K L hA hK b (U s t)) t ∧
        ∃ v : Cylinder3 p q → E, ContDiff ℝ ∞ (v ∘ cover3) ∧
          (⇑(U s t) : Cylinder3 p q → E) =ᵐ[volume] v ∧
          ∃ J : List (Fin 3) → L2Cylinder p q E,
            (∀ β, β.length ≤ 6 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β v) ∧
            (∑ β ∈ sw, ‖J β‖^2) ≤ T)
    (m : ℕ) (C : ℝ)
    (hbound : ∀ i t, t ∈ Ioo (-τ) τ → ∀ β, β.length ≤ m →
      ∀ v : Cylinder3 p q → E, ContDiff ℝ ∞ (v ∘ cover3) →
      (⇑(U i t) : Cylinder3 p q → E) =ᵐ[volume] v →
      ∀ J : L2Cylinder p q E, (⇑J : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β v → ‖J‖ ≤ C) :
      ∃ (V : ℝ × Cylinder3 p q → E) (P : List (Fin 3) → ℝ × Cylinder3 p q → E)
        (LJ : List (Fin 3) → ℝ → L2Cylinder p q E),
        let s := Ioo (-τ) τ
        let g := fun (z : ℝ × Point 2) => V (z.1,cover3 z.2)
        (∀ x, V (0,x) = f x + u₀ x) ∧
        (∀ β, ContinuousOn (P β) (s ×ˢ univ) ∧ ContinuousOn (LJ β) s) ∧
        ContDiffOn ℝ ∞ g (s ×ˢ univ) ∧
        (∀ t ∈ s, ∀ y : Point 2,
          fderiv ℝ g (t,y) (1,0) +
            ∑ j : Fin 3, A j (g (t,y)) (fderiv ℝ g (t,y) (0,ax j)) = 0) ∧
        (∀ t ∈ s, ∀ β, (⇑(LJ β t) : Cylinder3 p q → E) =ᵐ[volume] P β ∘ (t,·)) ∧
        (∀ t ∈ s, (∑ β ∈ StripNorm.words (Fin 3) 6, ‖LJ β t‖^2) ≤ T) ∧
        (∀ t ∈ s, ∀ β, β.length ≤ m → ‖LJ β t‖ ≤ C) ∧
        (∀ t ∈ s, ∀ β, mixed ax β (fun x => V (t,cover3 x) - f (cover3 x)) =
          fun x => P β (t,cover3 x)) := by
  classical
  obtain ⟨u,W,LJ,P,_,hLJ,hP,hU⟩ := repo_all_jet_limits_on hr hp hq
    f hf hfs A K L hA hK hAs b hb B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA
    hF hFb u₀ hu₀ hJ₀ v₀ hv₀ hT₀ hτ U hU₀
  let s := Ioo (-τ) τ
  have hzero : (0:ℝ) ∈ s := ⟨neg_lt_zero.mpr hτ,hτ⟩
  let V := fun (z : ℝ × Cylinder3 p q) => f z.2 + P [] z
  let G := fun (z : ℝ × Cylinder3 p q) => -(∑ j : Fin 3, A j (V z) (cylinderJet ax [j] f z.2 + P [j] z))
  let S := fun j (z : ℝ × Cylinder3 p q) => cylinderJet ax [j] f z.2 + P [j] z
  have hPP (β : List (Fin 3)) : ContinuousOn (P β) (s ×ˢ univ) :=
    repo_limit_jets_continuous s isOpen_Ioo u W (fun i t ht => ((hU i).2.2 t ht).2.1)
      (fun i t ht β => (((hU i).2.2 t ht).2.2.2.2 β).1)
      (fun i β t ht => (Classical.choose_spec (((hU i).2.2 t ht).2.2.2.2 β).2).continuousAt.continuousWithinAt)
      P hP β
  have hWL (β : List (Fin 3)) : ContinuousOn (LJ β) s :=
    (hLJ β).continuousOn (Eventually.of_forall fun i t ht =>
      (Classical.choose_spec (((hU i).2.2 t ht).2.2.2.2 β).2).continuousAt.continuousWithinAt)
  have hVL (β : List (Fin 3)) : ContinuousOn (fun z : ℝ × Cylinder3 p q =>
      cylinderJet ax β f z.2 + P β z) (s ×ˢ univ) :=
    ((continuous_of_continuous_cylinder_lift _
      (cylinderJet_comp_cover_smooth ax β f hfs).continuous).comp continuous_snd).continuousOn.add (hPP β)
  have hz (v : Cylinder3 p q → E) : cylinderJet ax [] v = v :=
    funext fun x => congrArg v (cover3_cylinderSection x)
  have hVC : ContinuousOn V (s ×ˢ univ) := by simpa only [V,hz] using hVL []
  have hGC : ContinuousOn G (s ×ˢ univ) := by
    apply ContinuousOn.neg
    exact continuousOn_finset_sum _ (fun j _ => ((hAs j).continuous.comp_continuousOn hVC).clm_apply (hVL [j]))
  obtain ⟨F,hF₀,hF₃⟩ := hFb 3
  have htime : ∀ t ∈ s, ∀ x, HasDerivAt (fun u => V (u,x)) (G (t,x)) t :=
    repo_limit_pointwise_time hr hp hq f hf hfs F hF₀ hF₃ A K L hA hK hAs b hb U u W hτ
      (fun i t ht => ((hU i).2.2 t ht).1) (fun i t ht => ((hU i).2.2 t ht).2.1)
      (fun i t ht => ((hU i).2.2 t ht).2.2.1)
      (fun i t ht β _ => (((hU i).2.2 t ht).2.2.2.2 β).1) T hT₀
      (fun i t ht β hβ => (Finset.single_le_sum (f := fun β => ‖W i β t‖^2)
        (fun _ _ => sq_nonneg _) (StripNorm.mem_words.mpr hβ)).trans ((hU i).2.2 t ht).2.2.2.1)
      P (fun β _ => hP β)
  have hsp (α : List (Fin 3)) (t : ℝ) (ht : t ∈ s) (y : Point 2) :
      HasFDerivAt (fun x => P α (t,cover3 x))
        (cylinderAxisCLM (fun j => P (α++[j]) (t,cover3 y))) y :=
    cylinderJet_limit_hasFDerivAt_spatial s u (fun i t ht => ((hU i).2.2 t ht).2.1) P hP α t ht y
  have hs' (t : ℝ) (ht : t ∈ s) (y : Point 2) :
      HasFDerivAt (fun x => V (t,cover3 x))
        (cylinderAxisCLM (fun j => S j (t,cover3 y))) y := by
    have hd := ((hfs.differentiable (by simp) y).hasFDerivAt).add (hsp [] t ht y)
    convert hd using 1
    ext d
    rw [ContinuousLinearMap.add_apply, ← cylinderAxisCLM_eq (fderiv ℝ (f ∘ cover3) y)]
    simp only [cylinderAxisCLM_apply,S,List.nil_append,smul_add,Finset.sum_add_distrib,cylinderJet_cover3]
    rfl
  let Z := fun α (z : ℝ × Point 2) => cylinderJet ax α f (cover3 z.2) + P α (z.1,cover3 z.2)
  have hZ (α : List (Fin 3)) : ContinuousOn (Z α) (s ×ˢ univ) :=
    (hVL α).comp (continuous_fst.prodMk (continuous_cover3.comp continuous_snd)).continuousOn
      (fun z hz => ⟨hz.1,mem_univ _⟩)
  have hZ0 : Z [] = fun (z : ℝ × Point 2) => V (z.1,cover3 z.2) := by
    funext z
    simp only [Z,V,hz]
  have hZX (α : List (Fin 3)) (t : ℝ) (ht : t ∈ s) (y : Point 2) :
      HasFDerivAt (fun x => Z α (t,x)) (cylinderAxisCLM (fun j => Z (α++[j]) (t,y))) y := by
    have hd := ((cylinderJet_comp_cover_smooth ax α f hfs).differentiable (by simp) y).hasFDerivAt.add
      (hsp α t ht y)
    convert hd using 1
    ext d
    rw [ContinuousLinearMap.add_apply, ← cylinderAxisCLM_eq
      (fderiv ℝ (cylinderJet ax α f ∘ cover3) y)]
    simp only [cylinderAxisCLM_apply,Z,smul_add,Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← cylinderJet_append ax α [j] f, cylinderJet_cover3]
    rfl
  have hZT (t : ℝ) (ht : t ∈ s) (y : Point 2) :
      HasDerivAt (fun s => Z [] (s,y)) ((transportTerm A hAs).eval Z (t,y)) t := by
    rw [transportTerm_eval,hZ0]
    exact htime t ht (cover3 y)
  have hSmooth := space_jet_time_smooth s isOpen_Ioo (convex_Ioo _ _) 0 hzero Z
    (transportTerm A hAs) hZ hZX hZT []
  rw [hZ0] at hSmooth
  have hC1 := cylinder_limit_C1 s isOpen_Ioo V G S hGC (fun j => hVL [j]) htime hs'
  refine ⟨V,P,LJ,?_,fun β => ⟨hPP β,hWL β⟩,hSmooth,?_,?_,?_,?_,?_⟩
  · intro x
    have H := (hP []).tendsto_at (show ((0:ℝ),x) ∈ s ×ˢ univ from ⟨hzero,mem_univ _⟩)
    have H' : Tendsto (fun i => cylinderJet ax [] (u i 0) x) atTop (𝓝 (u₀ x)) := by
      simp only [hz,fun i => (hU i).2.1]
      exact tendsto_const_nhds
    exact congrArg (f x + ·) (tendsto_nhds_unique H H').symm ▸ rfl
  · intro t ht y
    have hder := (hC1.2 (t,y) ⟨ht,mem_univ _⟩).fderiv
    rw [hder]
    simp only [timeSpaceCLM_apply,one_smul,zero_smul,map_zero,add_zero,zero_add,cylinderAxisCLM_axis]
    exact neg_add_cancel _
  · intro t ht β
    exact L2_limit_rep_of_pointwise (fun i => W i β t) (LJ β t)
      (fun i => cylinderJet ax β (u i t)) _ ((hLJ β).tendsto_at ht)
      (fun i => (((hU i).2.2 t ht).2.2.2.2 β).1)
      (fun x => (hP β).tendsto_at ⟨ht,mem_univ x⟩)
  · intro t ht
    have htend : Tendsto (fun i => ∑ β ∈ StripNorm.words (Fin 3) 6, ‖W i β t‖^2) atTop
        (𝓝 (∑ β ∈ StripNorm.words (Fin 3) 6, ‖LJ β t‖^2)) :=
      tendsto_finset_sum _ (fun β _ => ((hLJ β).tendsto_at ht).norm.pow 2)
    exact le_of_tendsto htend (Eventually.of_forall (fun i => ((hU i).2.2 t ht).2.2.2.1))
  · intro t ht β hm
    apply le_of_tendsto ((hLJ β).tendsto_at ht).norm
    refine Eventually.of_forall fun i => hbound i t ht β hm (u i t)
      ((hU i).2.2 t ht).2.1 ((hU i).2.2 t ht).2.2.1 (W i β t)
      (((hU i).2.2 t ht).2.2.2.2 β).1
  · intro t ht β
    have hbase : (fun x => V (t,cover3 x) - f (cover3 x)) = fun x => P [] (t,cover3 x) := by
      funext x
      exact add_sub_cancel_left _ _
    rw [hbase]
    induction β using List.reverseRecOn with
    | nil => rfl
    | append_singleton β j ih =>
      rw [Embedding.mixed_append,ih]
      funext x
      change fderiv ℝ (fun y => P β (t,cover3 y)) x (ax j) = _
      rw [(hsp β t ht x).fderiv,cylinderAxisCLM_axis]

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_exact_smooth_cylinder_solution_with_bound
