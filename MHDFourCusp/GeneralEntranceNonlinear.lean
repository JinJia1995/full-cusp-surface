import MHDFourCusp.GeneralEntranceCalculus

/-!
# Composition estimates for scaled differences of jets
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
variable {S E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : S → Point} {N k : ℕ} {r : S → ℝ} {f : S → Point → E}

open PressureWord (leibniz terms)
open PressureWord.Ordinary
variable {v : S → Point → E}

theorem resample {T : Type} (h : SmoothJetBound p N f) (a : T → S) :
    SmoothJetBound (p ∘ a) N (f ∘ a) := by
  refine ⟨fun t => h.1 (a t),fun α ha => ?_⟩
  obtain ⟨C,hC,b⟩ := h.2 α ha
  exact ⟨C,hC,fun t => b (a t)⟩

theorem eval_words {A : S → Point → E →L[ℝ] F}
    (hA : SmoothJetBound p N A) (h : SmoothJetBound p N f) :
    SmoothJetBound p N (fun s y => A s y (f s y)) := by
  refine ⟨fun s => (hA.1 s).clm_apply (h.1 s),?_⟩
  intro α hn
  have hb : Bound (fun s => terms 0 α (A s) (f s) (p s)) := by
    refine Bound.list (Commutator.splits 0 α)
      (fun u s => PressureWord.jet u.1 (A s) (p s) (PressureWord.jet u.2 (f s) (p s))) ?_
    rintro ⟨β,γ⟩ hbg
    have hlen := (Commutator.order_of_split hbg).2
    exact (hA.2 β (by omega)).apply (h.2 γ (by omega))
  exact hb.congr fun s => (leibniz (hA.1 s) (h.1 s) α).symm

theorem sum_words {I : Type} [Fintype I] (g : I → S → Point → E)
    (h : ∀ i, SmoothJetBound p N (g i)) :
    SmoothJetBound p N (fun s y => ∑ i, g i s y) := by
  classical
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => simpa using (SmoothJetBound.const (z := p) (N := N) (0 : E))
  | @insert i t ht ih => simpa only [Finset.sum_insert ht] using (h i).add ih

theorem diff_factor (h : SmoothJetBound p (N+1) (fun s y => r s • (f s y-v s y)))
    (hf : ∀ s, ContDiffAt ℝ ∞ (f s) (p s)) (hv : ∀ s, ContDiffAt ℝ ∞ (v s) (p s))
    (j : Index) :
    SmoothJetBound p N (fun s y => r s • (step j (f s) y-step j (v s) y)) := by
  apply (h.diff j).germ
  intro s
  filter_upwards [Sample.diff_near (hf s), Sample.diff_near (hv s)] with y h₁ h₂
  exact (DFunLike.congr_fun (((h₁.hasFDerivAt.sub h₂.hasFDerivAt).const_smul
    (r s)).fderiv) (Cartesian.e j)).symm

/-- A constant factor multiplying an error survives nonlinear substitution.
A common compact convex set is used only at the evaluation points. -/
theorem smooth_difference {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hf : SmoothJetBound p N f) (hv : SmoothJetBound p N v)
    (h₁ : ∀ s, f s (p s) ∈ K) (h₂ : ∀ s, v s (p s) ∈ K)
    (h : SmoothJetBound p N (fun s y => r s • (f s y-v s y)))
    {g : E → F} (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) :
    SmoothJetBound p N (fun s y => r s • (g (f s y)-g (v s y))) := by
  induction N generalizing F with
  | zero =>
    have sm (s : S) : ContDiffAt ℝ ∞ (fun y => r s • (g (f s y)-g (v s y))) (p s) :=
      contDiffAt_const.smul (((hg _ (h₁ s)).comp _ (hf.1 s)).sub
        ((hg _ (h₂ s)).comp _ (hv.1 s)))
    have hd (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (fderiv ℝ g) x :=
      (hg _ hx).fderiv_right (by simp)
    have base : Bound (fun s => r s • (g (f s (p s))-g (v s (p s)))) := by
      obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ g)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      obtain ⟨A,hA,hb⟩ := h.2 [] (Nat.zero_le _)
      refine ⟨max C 0*A,mul_nonneg (le_max_right _ _) hA,fun s => ?_⟩
      have bound := hc.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => (hg x hx).differentiableAt (by simp)) hC (h₂ s) (h₁ s)
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_left bound (norm_nonneg (r s))).trans ?_
      rw [mul_left_comm,← norm_smul]
      exact mul_le_mul (le_max_left _ _) (hb s) (norm_nonneg _) (le_max_right _ _)
    refine ⟨sm,fun α ha => ?_⟩
    have eq : α = [] := List.length_eq_zero_iff.mp (by omega)
    subst α
    exact base
  | succ m ih =>
    have hd (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (fderiv ℝ g) x :=
      (hg _ hx).fderiv_right (by simp)
    have hv₀ := ih hf.reduce hv.reduce h.reduce hg
    refine unsplit hv₀.1 (hv₀.2 [] (Nat.zero_le _)) ?_
    intro j
    have da := ih hf.reduce hv.reduce h.reduce hd
    have term := (eval_words da (hf.diff j)).add
      (eval_words (hv.reduce.comp hK h₂ hd) (diff_factor h hf.1 hv.1 j))
    apply term.germ
    intro s
    have local_g (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
      (((hg x hx).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ v => v.differentiableAt le_rfl
    have a := (hf.1 s).continuousAt.eventually (local_g _ (h₁ s))
    have b := (hv.1 s).continuousAt.eventually (local_g _ (h₂ s))
    filter_upwards [a,b,Sample.diff_near (hf.1 s),Sample.diff_near (hv.1 s)]
      with y hx hy hu hw
    have d := (((hx.hasFDerivAt.comp y hu.hasFDerivAt).sub
      (hy.hasFDerivAt.comp y hw.hasFDerivAt)).const_smul (r s))
    refine (DFunLike.congr_fun d.fderiv (Cartesian.e j)).trans ?_
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply,Function.comp_apply,map_smul,map_sub,← smul_add,
      sub_add_sub_cancel]
    rfl

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.resample
#print axioms MHDFourCusp.MHD.General.Entry.eval_words
#print axioms MHDFourCusp.MHD.General.Entry.sum_words
#print axioms MHDFourCusp.MHD.General.Entry.diff_factor
#print axioms MHDFourCusp.MHD.General.Entry.smooth_difference
