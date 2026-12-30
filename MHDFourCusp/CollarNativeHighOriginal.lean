import MHDFourCusp.CollarNativeHighFamily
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
theorem original_cylinder_high_energy_uniform
    {R : ℝ} (hR : 0 < R) (period : Fin 2 → ℝ) (hper : ∀ j, 0 < period j)
    (hp' : p = period 0) (hq' : q = period 1)
    (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E) (Q : E → Cusp.LocalEnergy.Form E)
    {Ω G H : Set E} (sys : Cusp.Branch.Symmetric A D Q Ω)
    (hG : IsOpen G) (hGΩ : G ⊆ Ω) (hH : IsCompact H) (hHG : H ⊆ G)
    (f : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (hF : ∀ β, β ≠ [] → MemLp (cylinderJet ax β f) 2 volume)
    (hFb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β, β.length ≤ n → ∀ x, ‖cylinderJet ax β f x‖ ≤ C)
    (M : ℝ) (m : ℕ) (Mh : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ J : Set E, IsCompact J ∧ J ⊆ G ∧ ∃ T : ℝ, 0 ≤ T ∧ ∃ Ch : ℝ, 0 ≤ Ch ∧
      ∀ (u₀ : Cylinder3 p q → E), ContDiff ℝ ∞ (u₀ ∘ cover3) →
      (∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α u₀) 2 volume) →
      (∑ α ∈ StripNorm.words (Fin 3) 6, (eLpNorm (cylinderJet ax α u₀) 2 volume).toReal) ≤ M →
      (∀ α, α.length ≤ m → MemLp (cylinderJet ax α u₀) 2 volume) →
      (∑ α ∈ StripNorm.words (Fin 3) m, (eLpNorm (cylinderJet ax α u₀) 2 volume).toReal) ≤ Mh →
      (∃ R ≥ (1:ℝ), cylinderTruncate R u₀ = u₀) →
      (∀ x, f x + u₀ x ∈ H) →
      ∃ (U : ℝ × Cylinder3 p q → E) (LJ : List (Fin 3) → ℝ → L2Cylinder p q E),
        let g := fun (z : ℝ × Point 2) => U (z.1,cover3 z.2)
        ContDiffOn ℝ ∞ g (Ioo (-ρ) ρ ×ˢ univ) ∧ (∀ x, U (0,x) = f x + u₀ x) ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ x, U (t,x) ∈ J) ∧
        (∀ t ∈ Ioo (-ρ) ρ, ∀ y : Point 2, fderiv ℝ g (t,y) (1,0) +
          ∑ j : Fin 3, (Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j (g (t,y)) (fderiv ℝ g (t,y) (0,ax j)) = 0) ∧
        (∀ t ∈ Icc (-ρ) ρ, Integrable (trueSixDensity (fun x => U (t,x) - f x)) ∧
          (∫ x, trueSixDensity (fun y => U (t,y) - f y) x) ≤ T) ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ β,
          (⇑(LJ β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β (fun x => U (t,x) - f x)) ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ β, β.length ≤ m → ‖LJ β t‖ ≤ Ch) := by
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
  obtain ⟨τ,hτ,T,hT,Ch,hCh,hSolve⟩ := repo_exact_truncated_high_family_uniform hr (min_le_left _ _) (min_le_right _ _)
    f hfm hf Abar K L hL hK hAbars b hb B hB K₀ L₀
    (fun x => (norm_metricOperator _).le.trans (hBnd x))
    (by simpa only [one_mul] using (metricOperator_lipschitz.comp hLip))
    B₀ hBc hc (fun x v => (hCo x v).trans_eq (metricOperator_inner _ _ _).symm) hSym hSelf
    hF hFb M m Mh
  have hEq (j : Fin 3) : EqOn (Abar j) ((Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j)
      (thickening d H) := by
    have hh : thickening d H ⊆ thickening δ H := thickening_mono (min_le_left _ _) _
    refine Fin.cases (motive := fun j => EqOn (Abar j)
      ((Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j) (thickening d H)) ?_ (fun i => ?_) j
    · exact hA.mono hh
    · exact (hD i).mono hh
  obtain ⟨ρ,hρ,hρτ,hNew⟩ := cylinder_recover_original Abar (Fin.cases A D) (fun j => (K j : ℝ))
    (fun j => (K j).2) hK H hd hτ hEq f hf T F hT hF₀
    (fun j x => hF₁ [j] (by simp) x)
  let J := cthickening (d/2) H
  refine ⟨ρ/2,by positivity,J,hH.cthickening,
    (cthickening_mono (show d/2 ≤ ε by have := min_le_right δ ε; dsimp [d]; linarith) H).trans hεG,
    T,hT,Ch,hCh,fun u hu hJu hM hJh hMh hcut hIni => ?_⟩
  obtain ⟨R',hR',hRcut⟩ := hcut
  obtain ⟨U,P,LJ,hU₀,_,hU,hP,hLJ,hEn,hHigh,hMixed⟩ := hSolve u hu hJu hM hJh hMh R' hR'
  have hU₀' (x) : U (0,x) = f x + u x := by rw [hU₀,hRcut]
  have hrep (t : ℝ) (ht : t ∈ Ioo (-τ) τ) (β : List (Fin 3)) :
      (⇑(LJ β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β (fun x => U (t,x) - f x) := by
    have hb : cylinderJet ax β (fun x => U (t,x) - f x) = P β ∘ (t,·) := by
      funext x
      exact congrFun (hMixed t ht β) (cylinderSection x) |>.trans
        (congrArg (fun y => P β (t,y)) (cover3_cylinderSection x))
    rw [hb]
    exact hLJ t ht β
  have hE (t : ℝ) (ht : t ∈ Ioo (-τ) τ) :
      Integrable (trueSixDensity (fun x => U (t,x) - f x)) ∧
        ∫ x, trueSixDensity (fun y => U (t,y) - f y) x ≤ T := by
    obtain ⟨hi,heq⟩ := trueSixDensity_of_rep (LJ · t) (fun β _ => hrep t ht β)
    exact ⟨hi,heq.trans_le (hEn t ht)⟩
  obtain ⟨hRange,hP'⟩ := hNew U hU (fun x => hU₀' x ▸ hIni x) hE hP
  have hs : Icc (-ρ) ρ ⊆ Ioo (-τ) τ := Icc_subset_Ioo (by linarith) hρτ
  have hsmall : Icc (-(ρ/2)) (ρ/2) ⊆ Icc (-ρ) ρ := Icc_subset_Icc (by linarith) (by linarith)
  have hsub := hsmall.trans hs
  exact ⟨U,LJ,hU.mono (prod_mono (Ioo_subset_Icc_self.trans hsub) Subset.rfl),hU₀',
    fun t ht => hRange t (hsmall ht),fun t ht => hP' t (Ioo_subset_Icc_self.trans hsmall ht),
    fun t ht => hE t (hsub ht),fun t ht => hrep t (hsub ht),fun t ht => hHigh t (hsub ht)⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.original_cylinder_high_energy_uniform
