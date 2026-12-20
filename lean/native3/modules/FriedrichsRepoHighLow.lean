import FriedrichsJetUniformSup
import FriedrichsKernelJetIdentity
import FriedrichsRepoSourceLp

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ContDiff
noncomputable section
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [CompleteSpace E] in
theorem repo_smoothed_spatial_jet_class
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (m : ℕ) (W : List (Fin 3) → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ m → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (α : List (Fin 3)) (hα : α.length ≤ m) :
    (⇑(repoKernelCLM hr i hp hq (W α)) : Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax α (coveredKernel (Cusp.Cartesian.kernel hr i) U) := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  have hk : ContDiff ℝ ∞ k := b.contDiff_normed
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  have hs := repoKernel_tsupport_cell hr i hp hq
  have hLp (β : List (Fin 3)) (hβ : β.length ≤ m) := (Lp.memLp (W β)).ae_eq (hW β hβ)
  have hzero : cylinderJet ax [] u = u := funext fun x => congrArg u (cover3_cylinderSection x)
  have h₀ : (hLp [] (by simp)).toLp _ = U :=
    Lp.ext ((MemLp.coeFn_toLp _).trans ((Filter.EventuallyEq.of_eq hzero).trans hU.symm))
  have hα' : (hLp α hα).toLp _ = W α :=
    Lp.ext ((MemLp.coeFn_toLp _).trans (hW α hα).symm)
  have he := mixedKernelCLM_on_smooth_jet k hk hc hs u hu m hLp α hα
  rw [h₀,hα'] at he
  change (⇑(compactKernelCLM k hk.continuous hc hs (W α)) : Cylinder3 p q → E) =ᵐ[volume] _
  rw [← he]
  refine (mixedKernelCLM_ae k hk hc hs α U).trans (Filter.Eventually.of_forall fun x => ?_)
  have H := congrFun (coveredKernel_mixed k hk hc U (Lp.memLp U) α) (cylinderSection x)
  simpa only [Function.comp_apply, cover3_cylinderSection, cylinderJet] using H.symm

/-- Two surplus positive orders suffice for the low derivatives of the
actual smoothed state, independent of its smoothing radius. -/
theorem repo_actual_state_low_order :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r : ℝ} (hr : 0 < r) (i : ℕ), r ≤ p/2 → r ≤ q/2 →
      ∀ (f u : Cylinder3 p q → E), ContDiff ℝ ∞ (f ∘ cover3) → ContDiff ℝ ∞ (u ∘ cover3) →
      ∀ (U : L2Cylinder p q E), ((⇑U : Cylinder3 p q → E) =ᵐ[volume] u) →
      ∀ (m : ℕ) (W : List (Fin 3) → L2Cylinder p q E) (M : ℝ), 0 ≤ M →
      (∀ β, β.length ≤ m → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u) →
      (∀ β, β.length ≤ m → ‖W β‖ ≤ M) →
      ∀ α : List (Fin 3), α.length+2 ≤ m → ∀ x : Cylinder3 p q,
        ‖cylinderJet ax α (fun y => f y + coveredKernel (Cusp.Cartesian.kernel hr i) U y) x‖ ≤
          ‖cylinderJet ax α f x‖ + C*M := by
  obtain ⟨C,hC,h⟩ := cylinderJet_sup_difference (p := p) (q := q) (E := E)
  refine ⟨C,hC,?_⟩
  intro r hr i hp hq f u hf hu U hU m W M hM hW hN α hα x
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  let g := coveredKernel k U
  have hg : ContDiff ℝ ∞ (g ∘ cover3) :=
    coveredKernel_contDiff b.hasCompactSupport_normed b.contDiff_normed (Lp.memLp U)
  have hZ (β : List (Fin 3)) : cylinderJet ax β (0 : Cylinder3 p q → E) = 0 := by
    induction β with
    | nil => rfl
    | cons j β ih =>
      unfold cylinderJet
      rw [Cusp.Chain.mixed_cons, show Cusp.Chain.directional ax j
        ((0 : Cylinder3 p q → E) ∘ cover3) = 0 from by ext z; simp [Cusp.Chain.directional]]
      exact ih
  have hn (β : List (Fin 3)) (hβ : β.length ≤ 2) :
      ‖repoKernelCLM hr i hp hq (W (α++β)) - 0‖ ≤ M := by
    rw [sub_zero]
    exact (repoKernelCLM_contraction hr i hp hq (W (α++β))).trans
      (hN (α++β) (by rw [List.length_append]; omega))
  have hbound := h g 0 hg (by change ContDiff ℝ ∞ (fun _ : Point 2 => (0:E)); exact contDiff_const)
    α (fun β => repoKernelCLM hr i hp hq (W β)) (fun _ => 0) M hM
    (fun β hβ => repo_smoothed_spatial_jet_class hr i hp hq u hu U hU m W hW (α++β)
      (by rw [List.length_append]; omega))
    (fun β _ => by rw [hZ]; exact Lp.coeFn_zero E 2 _)
    hn x
  rw [hZ,Pi.zero_apply,sub_zero] at hbound
  rw [cylinderJet_add α f g hf hg x]
  exact (norm_add_le _ _).trans (add_le_add_left hbound _)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_actual_state_low_order
