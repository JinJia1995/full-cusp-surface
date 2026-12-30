import MHDFourCusp.TiltedRestart27Roof
import MHDFourCusp.TiltedFixedCutHeight

/-!
# One family of actual localized heights for all cuts below the supremum

Use a common cutoff for the graph and its roof. On the support of the
cut, *every* height is between the incoming time and the end of the
microproblem. The six spatial derivatives of the augmented trace require
seven derivatives of the cut. Their uniformity is in the cut time for
each fixed amplitude, not across amplitudes.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Cusp.Chain Set Filter Topology
open scoped ContDiff

private abbrev es (j : Fin 3) : Space := Pi.single j 1

private theorem mixed_affine (β : List (Fin 3)) (s t : ℝ)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space) :
    mixed es β (fun y => t+s*f y) x =
      (if β = [] then t else 0) + s*mixed es β f x := by
  induction β generalizing f t with
  | nil => rfl
  | cons j β ih =>
    rw [mixed_cons,mixed_cons]
    have eq : Chain.directional es j (fun y => t+s*f y) =
        fun y => (0:ℝ)+s*Chain.directional es j f y := by
      funext y
      unfold Chain.directional
      rw [(((hf.differentiable (by simp) y).hasFDerivAt.const_mul s).const_add t).fderiv,
        zero_add]
      rfl
    have ds : ContDiff ℝ ∞ (Chain.directional es j f) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    rw [eq,ih 0 ds]
    simp

/-- The roof has the entire time gain ε⁵⁰ between the fixed physical
walls. Outside the two physical cylinders no extension of the old
pressure cell is required by this construction. -/
theorem family_threshold :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (c a t₀ : ℝ) (f : Space → ℝ), 0 < t₀ →
      ContDiff ℝ ∞ f → HeightPeriods f →
      (∀ x, f x ∈ Icc (1/2:ℝ) (3/2) ∧ slopeSize (grad f x) ≤ 2) →
      ∀ {I : Type} (s : I → ℝ), (∀ i, s i ∈ Icc 0 (2*ε^50)) →
      ∃ (R T : I → Space → ℝ) (H : ℝ), 0 ≤ H ∧
        LocalCutShape R T c (a+sideWidth ε/4) (ε^50) ∧
        (∀ i x, R i x ∈ Icc t₀ (t₀+6*ε^50)) ∧
        (∀ i x, |x 0-c| ≤ a → R i x = t₀+s i*f x ∧ T i x-R i x = ε^50) ∧
        ∀ i x (β : List (Fin 3)), 0 < β.length → β.length ≤ 7 →
          ‖mixed es β (R i) x‖ ≤ H := by
  filter_upwards [crop_threshold,self_mem_nhdsWithin] with ε crop he
  change 0 < ε at he
  intro c a t₀ f ht₀ hf per bound I s hs
  obtain ⟨χ,hχ,bχ,one,zero,slope⟩ := crop c a
  let R := fun i => cutAt t₀ χ f (s i) 0
  let T := fun i => cutAt t₀ χ f (s i) (ε^50)
  let F := cutAt 0 χ f 1 0
  have hF : ContDiff ℝ ∞ F := cutAt_smooth _ hχ hf _ _
  have hFlat (a' s' : ℝ) (x : Space) (hx : a+sideWidth ε/4 < |x 0-c|) :
      cutAt a' χ f s' 0 =ᶠ[𝓝 x] fun _ => a' := by
    have cont : Continuous (fun z : Space => |z 0-c|) :=
      ((continuous_apply _).sub continuous_const).abs
    filter_upwards [(isOpen_lt continuous_const cont).mem_nhds hx] with z hz
    rw [cutAt_apply,zero _ (le_of_lt hz),zero_mul,add_zero]
  obtain ⟨A,hA,words⟩ := flat_periodic_height_words F c (a+sideWidth ε/4) 0 7
    hF (cutAt_periodic _ _ per _ _) (hFlat _ _)
  have time (i : I) (x : Space) : R i x ∈ Icc t₀ (t₀+6*ε^50) := by
    have lo : 0 ≤ f x := (by norm_num : (0:ℝ) ≤ 1/2).trans (bound x).1.1
    have inc := mul_nonneg (hs i).1 lo
    have hi := (mul_le_of_le_one_left inc (bχ (x 0)).2).trans
      (mul_le_mul_of_nonneg_left (bound x).1.2 (hs i).1)
    rw [show R i = cutAt t₀ χ f (s i) 0 from rfl,cutAt_apply,add_zero]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (bχ _).1 inc),
      by linarith only [hi,(hs i).2,pow_pos he 50]⟩
  have gap (i : I) (x : Space) : T i x-R i x = χ (x 0)*ε^50 := by
    unfold T R
    rw [cutAt_apply,cutAt_apply]
    ring
  have hH : 0 ≤ 2*ε^50 := by positivity
  have h := slope t₀ f hf bound
  refine ⟨R,T,2*ε^50*A,mul_nonneg hH hA,?_,time,?_,?_⟩
  · refine ⟨fun _ => cutAt_smooth _ hχ hf _ _,fun _ => cutAt_smooth _ hχ hf _ _,
      fun _ => cutAt_periodic _ _ per _ _,fun _ => cutAt_periodic _ _ per _ _,
      (fun i => h _ (hs i) _ (left_mem_Icc.mpr (pow_pos he 50).le)),
      (fun i => h _ (hs i) _ (right_mem_Icc.mpr (pow_pos he 50).le)),
      fun i x => ht₀.trans_le (time i x).1,?_,fun i => ⟨t₀,hFlat t₀ (s i)⟩,?_⟩
    · intro i x
      rw [gap]
      exact ⟨mul_nonneg (bχ _).1 (pow_pos he _).le,
        mul_le_of_le_one_left (pow_pos he _).le (bχ _).2⟩
    · intro i x hx
      apply le_of_not_gt
      intro out
      have v := gap i x
      rw [zero _ out.le,zero_mul] at v
      exact (sub_pos.mpr hx).ne' v
  · intro i x hx
    rw [gap,one _ hx,one_mul]
    exact ⟨by simp [R,cutAt_apply,one _ hx],rfl⟩
  · intro i x β pos hβ
    have eq : R i = fun z => t₀ + s i * F z := by
      funext z
      unfold F R
      rw [cutAt_apply,cutAt_apply]
      ring
    have ne : β ≠ [] := fun e => by simp [e] at pos
    rw [eq,mixed_affine β (s i) t₀ hF,if_neg ne,zero_add,norm_mul,
      Real.norm_eq_abs,abs_of_nonneg (hs i).1]
    exact mul_le_mul (hs i).2 (words x β pos hβ) (norm_nonneg _) hH

end MHDFourCusp.MHD.GraphVector.FixedWall
end
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.family_threshold
