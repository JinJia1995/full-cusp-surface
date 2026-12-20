import FriedrichsExactSixContinuity
import FriedrichsExtendExactTime
import FriedrichsCylinderStateRecovery
import FriedrichsRepoPatchedBounded
import FriedrichsMetricOperator

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain Metric
open scoped ContDiff Topology NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2100
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Local smooth solutions of the unextended PDE, with a uniform time
and six-jet size over the whole bounded class of initial data. -/
theorem original_cylinder_energy_uniform
    {R : ℝ} (hR : 0 < R) (period : Fin 2 → ℝ) (hper : ∀ j, 0 < period j)
    (hp' : p = period 0) (hq' : q = period 1)
    (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E) (Q : E → Cusp.LocalEnergy.Form E)
    {Ω G H : Set E} (sys : Cusp.Branch.Symmetric A D Q Ω)
    (hG : IsOpen G) (hGΩ : G ⊆ Ω) (hH : IsCompact H) (hHG : H ⊆ G)
    (f : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (hF : ∀ β, β ≠ [] → MemLp (cylinderJet ax β f) 2 volume)
    (hFb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β, β.length ≤ n → ∀ x, ‖cylinderJet ax β f x‖ ≤ C)
    (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ J : Set E, IsCompact J ∧ J ⊆ G ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ (u₀ : Cylinder3 p q → E), ContDiff ℝ ∞ (u₀ ∘ cover3) →
      (∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α u₀) 2 volume) →
      (∑ α ∈ StripNorm.words (Fin 3) 6, (eLpNorm (cylinderJet ax α u₀) 2 volume).toReal) ≤ M →
      (∀ x, f x + u₀ x ∈ H) →
      ∃ U : ℝ × Cylinder3 p q → E,
        let g := fun (z : ℝ × Point 2) => U (z.1,cover3 z.2)
        ContDiffOn ℝ ∞ g (Ioo (-ρ) ρ ×ˢ univ) ∧ (∀ x, U (0,x) = f x + u₀ x) ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ x, U (t,x) ∈ J) ∧
        (∀ t ∈ Ioo (-ρ) ρ, ∀ y : Point 2, fderiv ℝ g (t,y) (1,0) +
          ∑ j : Fin 3, (Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j (g (t,y)) (fderiv ℝ g (t,y) (0,ax j)) = 0) ∧
        (∀ t ∈ Icc (-ρ) ρ, Integrable (trueSixDensity (fun x => U (t,x) - f x)) ∧
          (∫ x, trueSixDensity (fun y => U (t,y) - f y) x) ≤ T) ∧
        ContinuousOn (fun t => ∫ x, trueSixDensity (fun y => U (t,y) - f y) x) (Icc (-ρ) ρ) := by
  have sysG : Cusp.Branch.Symmetric A D Q G :=
    ⟨hG,fun y hy => sys.metric y (hGΩ hy),fun y hy => sys.positive y (hGΩ hy),
      fun y hy => sys.symmetry y (hGΩ hy),fun y hy => sys.longitudinal y (hGΩ hy),
      fun j y hy => sys.transverse j y (hGΩ hy),fun y hy => sys.adjA y (hGΩ hy),
      fun j y hy => sys.adjD j y (hGΩ hy)⟩
  obtain ⟨δ,hδ,A',D',Q',sys',hA,hD,_,hAcs,hDcs,hQcs⟩ := symmetric_system_extension sysG hH hHG
  obtain ⟨ε,hε,hεG⟩ := hH.exists_cthickening_subset_open hG hHG
  let d := min δ ε
  have hd : 0 < d := lt_min hδ hε
  let Abar := (Fin.cases A' D' : Fin 3 → E → E →L[ℝ] E)
  have hAbars (j : Fin 3) : ContDiff ℝ ∞ (Abar j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact contDiff_iff_contDiffAt.mpr (fun x => sys'.longitudinal x (mem_univ _))
    · exact contDiff_iff_contDiffAt.mpr (fun x => sys'.transverse i x (mem_univ _))
  have hAbarc (j : Fin 3) : HasCompactSupport (Abar j) :=
    Fin.cases (motive := fun j => HasCompactSupport (Abar j)) hAcs hDcs j
  choose L K hL hK using fun j => cutoff_lipschitz_and_bounded ((hAbars j).of_le (by simp)) (hAbarc j)
  have hQB : ContDiff ℝ 1 Q' := contDiff_iff_contDiffAt.mpr (fun x => sys'.metric x (mem_univ _))
  obtain ⟨c,L₀,K₀,hc,hLip,hBnd,hCo⟩ :=
    compact_metric_bounds Q' hQB (fun x => sys'.positive x (mem_univ _)) hQcs
  let B := metricOperator (E := E) ∘ Q'
  let B₀ := metricOperator (euclideanStateForm E)
  have hB : ContDiff ℝ 1 B := metricOperator.contDiff.comp hQB
  have hBc : HasCompactSupport (fun x => B x - B₀) := by
    have hh : (fun x => B x - B₀) = metricOperator ∘ (fun y => Q' y - euclideanStateForm E) :=
      funext (fun x => (map_sub metricOperator _ _).symm)
    rw [hh]
    exact hQcs.comp_left (map_zero _)
  have hAdj (j : Fin 3) (x v w : E) : Q' x (Abar j x v) w = Q' x v (Abar j x w) :=
    Fin.cases (motive := fun j => Q' x (Abar j x v) w = Q' x v (Abar j x w))
      (sys'.adjA x (mem_univ _) v w) (fun i => sys'.adjD i x (mem_univ _) v w) j
  have hSym (x v w : E) : ⟪B x v,w⟫_ℝ = ⟪v,B x w⟫_ℝ :=
    metricOperator_mul_selfadjoint (Q' x) (ContinuousLinearMap.id ℝ E)
      (sys'.symmetry x (mem_univ _)) (fun _ _ => rfl) v w
  have hSelf (j : Fin 3) (x v w : E) : ⟪(B x).comp (Abar j x) v,w⟫_ℝ = ⟪v,(B x).comp (Abar j x) w⟫_ℝ :=
    metricOperator_mul_selfadjoint (Q' x) (Abar j x) (sys'.symmetry x (mem_univ _)) (hAdj j x) v w
  let b (j : Fin 3) := (hF [j] (by simp)).toLp (cylinderJet ax [j] f)
  have hb (j : Fin 3) : (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f :=
    (hF [j] (by simp)).coeFn_toLp
  have hfm : AEStronglyMeasurable f volume :=
    (continuous_of_continuous_cylinder_lift f hf.continuous).aestronglyMeasurable
  obtain ⟨F,hF₀,hF₁⟩ := hFb 1
  let r := min (p/2) (q/2)
  have hr : 0 < r := lt_min (half_pos (Fact.out : 0 < p)) (half_pos (Fact.out : 0 < q))
  have hFzero (x : Cylinder3 p q) : ‖f x‖ ≤ F := by
    have hh := hF₁ [] (by simp) x
    rw [show cylinderJet ax [] f x = f x from congrArg f (cover3_cylinderSection x)] at hh
    exact hh
  obtain ⟨τ,hτ,T,hT,hSolve⟩ := repo_patched_cylinder_six_energy_uniform hr (min_le_left _ _) (min_le_right _ _)
    hR period hper hp' hq' A' D' Q' sys' (A := Abar) rfl f hfm hf K L hL hK hAbars b hb B hB K₀ L₀
    (fun x => (norm_metricOperator _).le.trans (hBnd x))
    (by simpa only [one_mul] using (metricOperator_lipschitz.comp hLip))
    B₀ hBc hc (fun x v => (hCo x v).trans_eq (metricOperator_inner _ _ _).symm) hSym hSelf
    hF hFb M F hFzero
  have hEq (j : Fin 3) : EqOn (Abar j) ((Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j)
      (thickening d H) := by
    have hh : thickening d H ⊆ thickening δ H := thickening_mono (min_le_left _ _) _
    refine Fin.cases (motive := fun j => EqOn (Abar j)
      ((Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j) (thickening d H)) ?_ (fun i => ?_) j
    · exact hA.mono hh
    · exact (hD i).mono hh
  obtain ⟨ρ,hρ,hρτ,hNew⟩ := cylinder_recover_original Abar (Fin.cases A D) (fun j => (K j : ℝ))
    (fun j => (K j).2) hK H hd (by positivity : 0 < τ/4) hEq f hf T F hT hF₀
    (fun j x => hF₁ [j] (by simp) x)
  let J := cthickening (d/2) H
  refine ⟨ρ/8,by positivity,J,hH.cthickening,
    (cthickening_mono (show d/2 ≤ ε by have := min_le_right δ ε; dsimp [d]; linarith) H).trans hεG,
    T,hT,fun u hu hJu hM hIni => ?_⟩
  obtain ⟨U,hU,hU₀,hP,hE⟩ := hSolve u hu hJu hM
  have hs : Icc (-ρ) ρ ⊆ Ioo (-(τ/4)) (τ/4) := Icc_subset_Ioo (by linarith) hρτ
  obtain ⟨hRange,hP'⟩ := hNew U hU (fun x => hU₀ x ▸ hIni x) hE hP
  have hsmall : Icc (-(ρ/8)) (ρ/8) ⊆ Ioo (-(ρ/4)) (ρ/4) := Icc_subset_Ioo (by linarith) (by linarith)
  have hmed : Icc (-(ρ/4)) (ρ/4) ⊆ Icc (-ρ) ρ := Icc_subset_Icc (by linarith) (by linarith)
  have hsub := hsmall.trans (Ioo_subset_Icc_self.trans hmed)
  obtain ⟨V,hV,hVU,hVD⟩ := extend_exact_quotient_time U hρ
    (hU.mono (prod_mono (Ioo_subset_Icc_self.trans hs) Subset.rfl))
  have hVeq (z : ℝ × Point 2) (hz : z.1 ∈ Ioo (-(ρ/4)) (ρ/4)) :
      fderiv ℝ (fun z : ℝ × Point 2 => V (z.1,cover3 z.2)) z (1,0) +
        ∑ j : Fin 3, Abar j (V (z.1,cover3 z.2))
          (fderiv ℝ (fun z : ℝ × Point 2 => V (z.1,cover3 z.2)) z (0,ax j)) = 0 := by
    rw [hVD z hz,hVU _ (Ioo_subset_Icc_self hz)]
    exact hP z.1 (hs (hmed (Ioo_subset_Icc_self hz))) z.2
  have hEnV (t : ℝ) (ht : t ∈ Ioo (-(ρ/4)) (ρ/4)) :
      Integrable (trueSixDensity (fun x => V (t,x) - f x)) ∧
        (∫ x, trueSixDensity (fun y => V (t,y) - f y) x) ≤ T := by
    simp_rw [hVU _ (Ioo_subset_Icc_self ht)]
    exact hE t (hs (hmed (Ioo_subset_Icc_self ht)))
  have hCE := exact_six_energy_continuous isOpen_Ioo (convex_Ioo _ _) V f Abar B hAbars hB hf hF
    (hFb 3) hV hVeq J hH.cthickening
    (fun t ht x => by rw [hVU _ (Ioo_subset_Icc_self ht)]; exact hRange t (hmed (Ioo_subset_Icc_self ht)) x)
    hSym hSelf hc hT (fun y v => (hCo y v).trans_eq
      ((metricOperator_inner _ _ _).symm.trans (real_inner_comm _ _))) hEnV
  refine ⟨U,hU.mono (Set.prod_mono (Ioo_subset_Icc_self.trans (hsub.trans hs)) Subset.rfl),hU₀,
    fun t ht => hRange t (hsub ht),fun t ht => hP' t (Ioo_subset_Icc_self.trans hsub ht),
    fun t ht => hE t (hs (hsub ht)),?_⟩
  exact (hCE.mono hsmall).congr (fun t ht => by simp_rw [hVU _ (Ioo_subset_Icc_self (hsmall ht))])

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.original_cylinder_energy_uniform
