import MHDFourCusp.CollarNativeExactBound
import FriedrichsTruncationLp
import FriedrichsRepoAllJetLimits
import FriedrichsRepoLimitDerivatives
import FriedrichsCylinderLimitC1
import FriedrichsLimitClass
import FriedrichsSmoothBootstrap

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 1900
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [ProperSpace E]
  [SecondCountableTopology (E →L[ℝ] E)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

open Filter
open scoped Topology
set_option maxHeartbeats 1650000

/-- Compact longitudinal truncations of a single smooth six-energy datum
have true smooth evolutions on one interval. The lifespan does not use
any higher norm of the truncations. -/
theorem repo_exact_truncated_high_family_uniform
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
    (M : ℝ) (m : ℕ) (Mh : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ T : ℝ, 0 ≤ T ∧ ∃ Ch : ℝ, 0 ≤ Ch ∧
      ∀ (u₀ : Cylinder3 p q → E), ContDiff ℝ ∞ (u₀ ∘ cover3) →
      (∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α u₀) 2 volume) →
      (∑ α ∈ StripNorm.words (Fin 3) 6, (eLpNorm (cylinderJet ax α u₀) 2 volume).toReal) ≤ M →
      (∀ α, α.length ≤ m → MemLp (cylinderJet ax α u₀) 2 volume) →
      (∑ α ∈ StripNorm.words (Fin 3) m, (eLpNorm (cylinderJet ax α u₀) 2 volume).toReal) ≤ Mh →
      ∀ R : ℝ, 1 ≤ R →
      ∃ (V : ℝ × Cylinder3 p q → E) (P : List (Fin 3) → ℝ × Cylinder3 p q → E)
        (LJ : List (Fin 3) → ℝ → L2Cylinder p q E),
        let s := Ioo (-τ) τ
        let g := fun (z : ℝ × Point 2) => V (z.1,cover3 z.2)
        (∀ x, V (0,x) = f x + cylinderTruncate R u₀ x) ∧
        (∀ β, ContinuousOn (P β) (s ×ˢ univ) ∧ ContinuousOn (LJ β) s) ∧
        ContDiffOn ℝ ∞ g (s ×ˢ univ) ∧
        (∀ t ∈ s, ∀ y : Point 2,
          fderiv ℝ g (t,y) (1,0) +
            ∑ j : Fin 3, A j (g (t,y)) (fderiv ℝ g (t,y) (0,ax j)) = 0) ∧
        (∀ t ∈ s, ∀ β, (⇑(LJ β t) : Cylinder3 p q → E) =ᵐ[volume] P β ∘ (t,·)) ∧
        (∀ t ∈ s, (∑ β ∈ StripNorm.words (Fin 3) 6, ‖LJ β t‖^2) ≤ T) ∧
        (∀ t ∈ s, ∀ β, β.length ≤ m → ‖LJ β t‖ ≤ Ch) ∧
        (∀ t ∈ s, ∀ β, mixed ax β (fun x => V (t,cover3 x) - f (cover3 x)) =
          fun x => P β (t,cover3 x)) := by
  classical
  let W := StripNorm.words (Fin 3) 6
  obtain ⟨C,hC,hCb⟩ := cylinderTruncate_uniform_squared_jet_sum (p := p) (q := q) (E := E) 6
  let e₀ := (K₀ : ℝ) * (C*M^2)
  have he₀ : 0 ≤ e₀ := mul_nonneg K₀.2 (mul_nonneg hC (sq_nonneg M))
  let T := (e₀ + 1)/c
  have hT : 0 ≤ T := div_nonneg (add_nonneg he₀ zero_le_one) hc.le
  have hGap : e₀ < c*T := by
    dsimp [T]
    rw [mul_comm c, div_mul_cancel₀ _ hc.ne']
    exact lt_add_of_pos_right _ zero_lt_one
  let ok := {w : Cylinder3 p q → E // ContDiff ℝ ∞ (w ∘ cover3) ∧
    (∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α w) 2 volume) ∧
    (∑ α ∈ W, (eLpNorm (cylinderJet ax α w) 2 volume).toReal) ≤ M ∧
    (∀ α, α.length ≤ m → MemLp (cylinderJet ax α w) 2 volume) ∧
    (∑ α ∈ StripNorm.words (Fin 3) m, (eLpNorm (cylinderJet ax α w) 2 volume).toReal) ≤ Mh}
  let S := ok × ({R : ℝ // 1 ≤ R} × ℕ)
  let u : S → Cylinder3 p q → E := fun s => cylinderTruncate s.2.1.1 s.1.1
  have hu (s : S) : ContDiff ℝ ∞ (u s ∘ cover3) := cylinderTruncate_smooth _ _ s.1.2.1
  have hJ (s : S) (α : List (Fin 3)) : MemLp (cylinderJet ax α (u s)) 2 volume :=
    cylinderTruncate_all_jet_memLp (zero_lt_one.trans_le s.2.1.2) s.1.1 s.1.2.1 α
  have hzero (s : S) : MemLp (u s) 2 volume := by
    simpa only [show cylinderJet ax [] (u s) = u s from
      funext fun x => congrArg (u s) (cover3_cylinderSection x)] using hJ s []
  let v : S → L2Cylinder p q E := fun s => (hzero s).toLp (u s)
  have hv (s : S) : (⇑(v s) : Cylinder3 p q → E) =ᵐ[volume] u s := (hzero s).coeFn_toLp
  obtain ⟨F,hF₀,hF₃⟩ := hFb 3
  have hInit (s : S) : (K₀ : ℝ) * ∑ α ∈ W, (eLpNorm (cylinderJet ax α (u s)) 2 volume).toReal^2 ≤ e₀ := by
    let m := ∑ α ∈ W, (eLpNorm (cylinderJet ax α s.1.1) 2 volume).toReal
    have hm : 0 ≤ m := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    have hh : m ≤ M := s.1.2.2.2.1
    have hsq := pow_le_pow_left₀ hm hh 2
    exact mul_le_mul_of_nonneg_left
      ((hCb s.2.1.1 s.2.1.2 volume s.1.1 s.1.2.1 s.1.2.2.1).trans
        (mul_le_mul_of_nonneg_left hsq hC)) K₀.2
  obtain ⟨τ,hτ,U,hU⟩ := repo_approximate_family_common_time (fun _ : S => r) (fun _ => hr) (fun s => s.2.2)
    (fun _ => hp) (fun _ => hq) f hf hfs (fun β hn _ => hF β hn) F hF₀ hF₃
    A K L hA hK hAs b hb B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA
    u hu (fun s β _ => hJ s β) v hv hT e₀
    hInit hGap
  let ss := Ioo (-τ) τ
  have hall (s : S) := repo_actual_consistent_jets hr s.2.2 hp hq f hf hfs hF hFb A K L hA hK hAs b hb
    (U s) hτ (fun t ht => ((hU s).2 t ht).2.1) (u s) (hu s) (by rw [(hU s).1]; exact hv s) (hJ s)
  choose u' W' hu₀' hW₀ hW using hall
  have hlow (i : S) (t : ℝ) (ht : t ∈ ss) :
      (∑ β ∈ StripNorm.words (Fin 3) 6, ‖W' i β t‖^2) ≤ T := by
    obtain ⟨_,_,v,hv,hvu,J,hJ,hJb⟩ := (hU i).2 t ht
    have H := hW i t ht
    have he := eq_of_smooth_cylinder_ae (u' i t) v H.1 hv (H.2.1.symm.trans hvu)
    have h₁ β (hβ : β ∈ StripNorm.words (Fin 3) 6) : W' i β t = J β := by
      apply Lp.ext
      have hb' := (H.2.2 β).1
      rw [he] at hb'
      exact hb'.trans (hJ β (StripNorm.mem_words.mp hβ)).symm
    exact le_trans (le_of_eq (Finset.sum_congr rfl (fun β hβ => congrArg (fun z => ‖z‖^2) (h₁ β hβ)))) hJb
  obtain ⟨Cm,hCm,hCmb⟩ := cylinderTruncate_uniform_squared_jet_sum (p := p) (q := q) (E := E) m
  let E₀ := (K₀ : ℝ) * (Cm*Mh^2)
  have hE₀ : 0 ≤ E₀ := mul_nonneg K₀.2 (mul_nonneg hCm (sq_nonneg Mh))
  have hInitHigh (s : S) (j : ℕ) (hj : j ≤ m) :
      (K₀ : ℝ) * ∑ β ∈ StripNorm.words (Fin 3) j, ‖W' s β 0‖^2 ≤ E₀ := by
    let total := ∑ α ∈ StripNorm.words (Fin 3) m, (eLpNorm (cylinderJet ax α s.1.1) 2 volume).toReal
    have htotal : 0 ≤ total := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    have hMh : total ≤ Mh := s.1.2.2.2.2.2
    have hsq := pow_le_pow_left₀ htotal hMh 2
    have hle : ∑ β ∈ StripNorm.words (Fin 3) j, ‖W' s β 0‖^2 ≤
        ∑ β ∈ StripNorm.words (Fin 3) m, ‖W' s β 0‖^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro β hb
        exact StripNorm.mem_words.mpr ((StripNorm.mem_words.mp hb).trans hj)
      · intro β _ _; positivity
    apply (mul_le_mul_of_nonneg_left hle K₀.2).trans
    have hh := hCmb s.2.1.1 s.2.1.2 volume s.1.1 s.1.2.1 s.1.2.2.2.2.1
    simp only [hW₀,Lp.norm_toLp] 
    exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hsq hCm)) K₀.2
  have hAllBound (j : ℕ) (hj : j ≤ m) : ∃ R : ℝ, 0 ≤ R ∧ ∀ i t, t ∈ ss → ∀ β, β.length ≤ j → ‖W' i β t‖ ≤ R := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj6 : j ≤ 6
      · refine ⟨Real.sqrt T,Real.sqrt_nonneg _,fun i t ht β hβ => ?_⟩
        exact (Real.le_sqrt (norm_nonneg _) hT).2
          ((Finset.single_le_sum (f := fun β => ‖W' i β t‖^2) (fun _ _ => sq_nonneg _)
            (StripNorm.mem_words.mpr (hβ.trans hj6))).trans (hlow i t ht))
      · obtain ⟨M',hM',hprev⟩ := ih (j-1) (by omega) (by omega)
        obtain ⟨F₀,hF₀,hFsup⟩ := hFb (j-3)
        exact repo_persist_high_jets j (by omega) (fun _ : S => r) (fun _ => hr) (fun s => s.2.2)
          (fun _ => hp) (fun _ => hq) f hf hfs (fun β hn _ => hF β hn) F₀ hF₀ hFsup
          A K L hA hK hAs b hb B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA U u' W' hτ
          (fun i t ht => ((hU i).2 t ht).2.1) (fun i t ht => (hW i t ht).1)
          (fun i t ht => (hW i t ht).2.1) (fun i t ht β _ => ((hW i t ht).2.2 β).1)
          (fun i t ht β _ => ((hW i t ht).2.2 β).2) M' hM' hprev E₀ hE₀ (fun i => hInitHigh i j hj)
  obtain ⟨Ch,hCh,hBound⟩ := hAllBound m le_rfl
  refine ⟨τ,hτ,T,hT,Ch,hCh,fun u₀ hu₀ hJ₀ hM hJh hMh R hR => ?_⟩
  let i : ℕ → S := fun k => (⟨u₀,hu₀,hJ₀,hM,hJh,hMh⟩,⟨R,hR⟩,k)
  let s := i 0
  have he (k : ℕ) : v (i k) = v s := by
    apply Lp.ext
    exact (hv (i k)).trans (hv s).symm
  apply repo_exact_smooth_cylinder_solution_with_bound hr hp hq f hf hfs A K L hA hK hAs b hb
    B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA hF hFb
    (u s) (hu s) (hJ s) (v s) (hv s) hT hτ (fun k => U (i k))
    (fun k => ⟨((hU (i k)).1).trans (he k),(hU (i k)).2⟩) m Ch
  intro k t ht β hβ v hv hve J hJ
  have he := eq_of_smooth_cylinder_ae (u' (i k) t) v (hW (i k) t ht).1 hv ((hW (i k) t ht).2.1.symm.trans hve)
  have heq : J = W' (i k) β t := by
    apply Lp.ext
    have hh := ((hW (i k) t ht).2.2 β).1
    rw [he] at hh
    exact hJ.trans hh.symm
  rw [heq]
  exact hBound _ _ ht _ hβ

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_exact_truncated_high_family_uniform
