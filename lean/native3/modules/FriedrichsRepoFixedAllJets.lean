import FriedrichsRepoFixedL2Limit
import FriedrichsRepoActualL2Limit
import FriedrichsRepoConsistentJets
import FriedrichsRepoPersistHigh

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

theorem repo_all_jet_limits_on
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
            (∑ β ∈ sw, ‖J β‖^2) ≤ T) :
      ∃         (u : ℕ → ℝ → Cylinder3 p q → E)
        (W : ℕ → List (Fin 3) → ℝ → L2Cylinder p q E)
        (LJ : List (Fin 3) → ℝ → L2Cylinder p q E)
        (P : List (Fin 3) → ℝ × Cylinder3 p q → E),
        (∀ m : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ i t, t ∈ Ioo (-τ) τ → ∀ β, β.length ≤ m → ‖W i β t‖ ≤ R) ∧
        (∀ β, TendstoUniformlyOn (fun i t => W i β t) (LJ β) atTop (Ioo (-τ) τ)) ∧
        (∀ β, TendstoUniformlyOn
          (fun i (z : ℝ × Cylinder3 p q) => cylinderJet ax β (u i z.1) z.2)
          (P β) atTop (Ioo (-τ) τ ×ˢ univ)) ∧
        (∀ i, U i 0 = v₀ ∧ u i 0 = u₀ ∧ ∀ t ∈ Ioo (-τ) τ,
          HasDerivAt (U i) (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U i t)) t ∧
          ContDiff ℝ ∞ (u i t ∘ cover3) ∧
          (⇑(U i t) : Cylinder3 p q → E) =ᵐ[volume] u i t ∧
          (∑ β ∈ StripNorm.words (Fin 3) 6, ‖W i β t‖^2) ≤ T ∧
          ∀ β, (⇑(W i β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β (u i t) ∧
            ∃ hG : MemLp (cylinderJet ax β (repoTransportSource hr i f A (U i t))) 2 volume,
              HasDerivAt (W i β) (-repoKernelCLM hr i hp hq (hG.toLp _)) t) := by
  classical
  obtain ⟨Bf,hBf,hFb₃⟩ := hFb 3
  obtain ⟨V,_,_,hL,_,hU⟩ := repo_approximate_L2_limit_on hr hp hq f hf hfs A K L hA hK hAs b hb
    B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA (fun β hn _ => hF β hn)
    Bf hBf hFb₃ hT₀ v₀ hτ U hU₀
  let s := Ioo (-τ) τ
  have hall (i : ℕ) := repo_actual_consistent_jets hr i hp hq f hf hfs hF hFb A K L hA hK hAs b hb
    (U i) hτ (fun t ht => ((hU i).2 t ht).1) u₀ hu₀ (by rw [(hU i).1]; exact hv₀) hJ₀
  choose u W hu₀' hW₀ hW using hall
  have hlow (i : ℕ) (t : ℝ) (ht : t ∈ s) :
      (∑ β ∈ StripNorm.words (Fin 3) 6, ‖W i β t‖^2) ≤ T := by
    obtain ⟨_,v,hv,hvu,J,hJ,hJb⟩ := (hU i).2 t ht
    have H := hW i t ht
    have he := eq_of_smooth_cylinder_ae (u i t) v H.1 hv (H.2.1.symm.trans hvu)
    have h₁ β (hβ : β ∈ StripNorm.words (Fin 3) 6) : W i β t = J β := by
      apply Lp.ext
      have hb' := (H.2.2 β).1
      rw [he] at hb'
      exact hb'.trans (hJ β (StripNorm.mem_words.mp hβ)).symm
    exact le_trans (le_of_eq (Finset.sum_congr rfl (fun β hβ => congrArg (fun z => ‖z‖^2) (h₁ β hβ)))) hJb
  have hAllBound (m : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ i t, t ∈ s → ∀ β, β.length ≤ m → ‖W i β t‖ ≤ R := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m ≤ 6
      · refine ⟨Real.sqrt T,Real.sqrt_nonneg _,fun i t ht β hβ => ?_⟩
        exact (Real.le_sqrt (norm_nonneg _) hT₀).2
          ((Finset.single_le_sum (f := fun β => ‖W i β t‖^2) (fun _ _ => sq_nonneg _)
            (StripNorm.mem_words.mpr (hβ.trans hm))).trans (hlow i t ht))
      · obtain ⟨M,hM,hprev⟩ := ih (m-1) (by omega)
        obtain ⟨F₀,hF₀,hFsup⟩ := hFb (m-3)
        let E₀ := (K₀ : ℝ) * ∑ β ∈ StripNorm.words (Fin 3) m, ‖(hJ₀ β).toLp _‖^2
        have hE₀ : 0 ≤ E₀ := mul_nonneg K₀.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        refine repo_persist_high_jets m (by omega) (fun _ => r) (fun _ => hr) id
          (fun _ => hp) (fun _ => hq) f hf hfs (fun β hn _ => hF β hn) F₀ hF₀ hFsup
          A K L hA hK hAs b hb B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA U u W hτ
          (fun i t ht => ((hU i).2 t ht).1) (fun i t ht => (hW i t ht).1)
          (fun i t ht => (hW i t ht).2.1) (fun i t ht β _ => ((hW i t ht).2.2 β).1)
          (fun i t ht β _ => ((hW i t ht).2.2 β).2) M hM hprev E₀ hE₀ (fun i => ?_)
        simp only [hW₀,E₀,le_refl]
  have hz (i : ℕ) (t : ℝ) (ht : t ∈ s) : W i [] t = U i t := by
    apply Lp.ext
    have H := hW i t ht
    have H' := (H.2.2 []).1
    have hzero : cylinderJet ax [] (u i t) = u i t := funext fun x => congrArg (u i t) (cover3_cylinderSection x)
    exact (H'.trans (Filter.EventuallyEq.of_eq hzero)).trans H.2.1.symm
  have hL₀ : TendstoUniformlyOn (fun i t => W i [] t) V atTop s := by
    rw [Metric.tendstoUniformlyOn_iff] at hL ⊢
    intro ε hε
    filter_upwards [hL ε hε] with n hn t ht
    simpa only [hz n t ht] using hn t ht
  have hClass (α : List (Fin 3)) : ∃ L : ℝ → L2Cylinder p q E,
      TendstoUniformlyOn (fun i t => W i α t) L atTop s := by
    obtain ⟨M,hM,hBound⟩ := hAllBound (α.length+1)
    exact cylinderJet_uniform_lower_limits ax (α.length+1) s (fun i t β => W i β t) V hL₀ M hM hBound
      (fun i t ht => ⟨u i t,(hW i t ht).1,fun β _ => ((hW i t ht).2.2 β).1⟩) α (by omega)
  have hPoint (α : List (Fin 3)) : ∃ L : ℝ × Cylinder3 p q → E,
      TendstoUniformlyOn (fun i (z : ℝ × Cylinder3 p q) => cylinderJet ax α (u i z.1) z.2)
        L atTop (s ×ˢ univ) :=
    cylinderJet_uniform_sup_limit s α u (fun i t β => W i β t) (fun i t ht => (hW i t ht).1)
      (fun i t ht β _ => ((hW i t ht).2.2 (α++β)).1) (fun β _ => hClass (α++β))
  choose LJ hLJ using hClass
  choose P hP using hPoint
  exact ⟨u,W,LJ,P,hAllBound,hLJ,hP,fun i => ⟨(hU i).1,hu₀' i,fun t ht =>
    ⟨((hU i).2 t ht).1,(hW i t ht).1,(hW i t ht).2.1,hlow i t ht,(hW i t ht).2.2⟩⟩⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_all_jet_limits_on
