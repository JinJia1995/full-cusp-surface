import FriedrichsJetInterpolation
import FriedrichsRadiusLimitL2
import Mathlib.Topology.MetricSpace.Cauchy

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Filter
open scoped ContDiff Topology
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable {κ X : Type*}

omit [CompleteSpace E] in
theorem cylinderJet_class_interpolation (e : κ → Point 2) (α : List κ) (j : κ)
    (u v : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3)) (hv : ContDiff ℝ ∞ (v ∘ cover3))
    (U V : List κ → L2Cylinder p q E)
    (hU : ∀ β, β.length ≤ α.length+2 → (⇑(U β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet e β u)
    (hV : ∀ β, β.length ≤ α.length+2 → (⇑(V β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet e β v) :
    ‖U (α++[j])-V (α++[j])‖^2 ≤ ‖U α-V α‖ * ‖U ((α++[j])++[j])-V ((α++[j])++[j])‖ := by
  have hp (β : List κ) (hβ : β.length ≤ α.length+2) : MemLp (cylinderJet e β (u-v)) 2 volume := by
    rw [cylinderJet_sub e β hu hv]
    exact ((Lp.memLp (U β)).ae_eq (hU β hβ)).sub ((Lp.memLp (V β)).ae_eq (hV β hβ))
  have he (β : List κ) (hβ : β.length ≤ α.length+2) : (hp β hβ).toLp _ = U β - V β := by
    apply Lp.ext
    have h₁ := (hp β hβ).coeFn_toLp
    have hsub : cylinderJet e β (u-v) =ᵐ[volume] cylinderJet e β u - cylinderJet e β v :=
      Filter.EventuallyEq.of_eq (cylinderJet_sub e β hu hv)
    exact h₁.trans (hsub.trans (((hU β hβ).sub (hV β hβ)).symm.trans
      (Lp.coeFn_sub (U β) (V β)).symm))
  have h := cylinderJet_interpolation e α j (u-v) (hu.sub hv)
    (hp α (by omega)) (hp (α++[j]) (by simp)) (hp ((α++[j])++[j]) (by simp))
  rwa [he (α ++ [j]) (by simp), he α (by omega), he ((α ++ [j]) ++ [j]) (by simp)] at h

/-- Strong convergence of the zero-th class and bounded order-k jets
give uniform strong convergence of all jets strictly below k. -/
theorem cylinderJet_uniform_lower_limits (e : κ → Point 2) (k : ℕ) (s : Set X)
    (J : ℕ → X → List κ → L2Cylinder p q E) (U : X → L2Cylinder p q E)
    (hU : TendstoUniformlyOn (fun n t => J n t []) U atTop s)
    (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ n t, t ∈ s → ∀ β, β.length ≤ k → ‖J n t β‖ ≤ M)
    (hrep : ∀ n t, t ∈ s → ∃ v : Cylinder3 p q → E, ContDiff ℝ ∞ (v ∘ cover3) ∧
      ∀ β, β.length ≤ k → (⇑(J n t β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet e β v) :
    ∀ β, β.length < k → ∃ L : X → L2Cylinder p q E,
      TendstoUniformlyOn (fun n t => J n t β) L atTop s := by
  have hc (β : List κ) : β.length < k → UniformCauchySeqOn (fun n t => J n t β) atTop s := by
    induction β using List.reverseRecOn with
    | nil => exact fun _ => hU.uniformCauchySeqOn
    | append_singleton α j ih =>
      intro hlen
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have hden : 0 < 2*M+1 := by linarith
      have hal : α.length < k := by simp at hlen; omega
      have hi := Metric.uniformCauchySeqOn_iff.mp (ih hal) (ε^2/(2*M+1)) (by positivity)
      obtain ⟨N,hN⟩ := hi
      refine ⟨N,fun n hn m hm t ht => ?_⟩
      obtain ⟨v,hv,hnrep⟩ := hrep n t ht
      obtain ⟨w,hw,hmrep⟩ := hrep m t ht
      have hk : α.length+2 ≤ k := by simp at hlen; omega
      have hi' := cylinderJet_class_interpolation e α j v w hv hw (J n t) (J m t)
        (fun β hβ => hnrep β (hβ.trans hk)) (fun β hβ => hmrep β (hβ.trans hk))
      have hlast (i : ℕ) := hJ i t ht ((α++[j])++[j]) (by simpa using hk)
      have hd : ‖J n t ((α++[j])++[j]) - J m t ((α++[j])++[j])‖ ≤ 2*M :=
        (norm_sub_le _ _).trans (by linarith only [hlast n,hlast m])
      have hsmall := hN n hn m hm t ht
      rw [dist_eq_norm] at hsmall ⊢
      have hh := (lt_div_iff₀ hden).mp hsmall
      have hs := hi'.trans (mul_le_mul_of_nonneg_left
        (hd.trans (show 2*M ≤ 2*M+1 by linarith)) (norm_nonneg _))
      by_contra! hbad
      nlinarith only [hh,hs,hbad,hε, sq_nonneg (‖J n t (α++[j]) - J m t (α++[j])‖-ε)]
  intro β hβ
  have h := hc β hβ
  classical
  let L : X → L2Cylinder p q E := fun t =>
    if ht : t ∈ s then Classical.choose (cauchySeq_tendsto_of_complete
      (by simpa only [CauchySeq, Function.comp_apply] using h.cauchy_map ht)) else 0
  refine ⟨L,h.tendstoUniformlyOn_of_tendsto (fun t ht => ?_)⟩
  simpa only [L,dif_pos ht] using Classical.choose_spec (cauchySeq_tendsto_of_complete
    (by simpa only [CauchySeq, Function.comp_apply] using h.cauchy_map ht :
      CauchySeq (fun n => J n t β)))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderJet_uniform_lower_limits
