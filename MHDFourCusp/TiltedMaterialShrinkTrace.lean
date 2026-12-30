import MHDFourCusp.TiltedMaterialShrinkPacked
import TraceLimit

/-!
# Quantitative left traces of mixed jets in a shrinking cell

Use one of the thirteen controlled letters for a time derivative.
The other twelve letters have Lipschitz, rather than merely Hölder,
traces. There is no hypothesis about the field at the last time.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MaterialShrink
open Cusp Cusp.Chain Set Filter Topology
open scoped ContDiff

variable {X D κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem normalUnits_lower {ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1)
    (w : Frame.Q (Fin 2) X) : ‖w‖ ≤ ‖normalUnits ε w‖ := by
  change ‖w‖ ≤ ‖(w.1, w.2.1, ε⁻¹ • w.2.2)‖
  simp only [Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he)]
  exact max_le_max le_rfl (max_le_max le_rfl
    (le_mul_of_one_le_left (le_trans (norm_nonneg _) (le_max_left _ _)) ((one_le_inv₀ he).mpr he₁)))

variable [FiniteDimensional ℝ D] [CompleteSpace X]
  {a b : Strip.Point 2} {L : Strip.Point 2 →L[ℝ] D} {e : κ → D} {t : κ}
  {f : D → Frame.Q (Fin 2) X} {s₀ T ε B : ℝ}

def samples (a b : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D) (e : κ → D)
    (t : κ) (f : D → Frame.Q (Fin 2) X) (β : List κ) (s : ℝ) (z : Icc a b) :=
  mixed e β f (s • e t + L z.val)

theorem trace_of_drift (hs : s₀ < T) (he : 0 < ε) (he₁ : ε ≤ 1)
    (near : ∀ s ∈ Ico s₀ T, ∀ y : Icc a b,
      ∀ᶠ x in 𝓝 (s • e t + L y.val), ContDiffAt ℝ ∞ f x)
    (initial : ∀ y : Icc a b, ∀ β : List κ, β.length ≤ 13 →
      ‖samples a b L e t (normalUnits ε ∘ f) β s₀ y‖ ≤ B)
    (drift : ∀ s ∈ Ico s₀ T, ∀ y : Icc a b, ∀ β : List κ, β.length ≤ 13 →
      ‖samples a b L e t f β s y - samples a b L e t f β s₀ y‖ ≤ ε^5)
    (β : List κ) (hβ : β.length ≤ 12) :
    ∃ g : Icc a b → Frame.Q (Fin 2) X, Continuous g ∧
      TendstoUniformly (samples a b L e t f β) g (𝓝[<] T) ∧
      (∀ s ∈ Ico s₀ T, ∀ y, ‖g y - samples a b L e t f β s y‖ ≤ (B+1)*(T-s)) ∧
      ∀ y, ‖g y - samples a b L e t f β s₀ y‖ ≤ ε^5 := by
  have germ (s : ℝ) (h : s ∈ Ico s₀ T) :=
    smooth_on_slice (a := a) (b := b) (L := L) (v := s • e t) (near s h)
  have h₀ : s₀ ∈ Ico s₀ T := ⟨le_rfl,hs⟩
  let γ := β ++ [t]
  have hγ : γ.length ≤ 13 := by simp only [γ,List.length_append,List.length_singleton]; omega
  have start (y : Icc a b) : ‖samples a b L e t f γ s₀ y‖ ≤ B := by
    obtain ⟨u,hu,eq⟩ := germ s₀ h₀
    have eq' : normalUnits ε ∘ u =ᶠ[𝓝 (s₀ • e t + L y.val)] normalUnits ε ∘ f :=
      (eq y).mono fun _ h => congrArg (normalUnits ε) h
    refine (normalUnits_lower he he₁ _).trans ?_
    have hh := initial y γ hγ
    unfold samples at hh ⊢
    rw [← (Germ.mixed_eventuallyEq e γ eq').self_of_nhds,linear_mixed e _ _ hu,
      (Germ.mixed_eventuallyEq e γ (eq y)).self_of_nhds] at hh
    exact hh
  have hd (s : ℝ) (h : s ∈ Ico s₀ T) (y : Icc a b) :
      HasDerivAt (fun u => samples a b L e t f β u y) (samples a b L e t f γ s y) s := by
    obtain ⟨u,hu,eq⟩ := germ s h
    exact path_deriv e t β f (ContinuousLinearMap.id ℝ _) (L y.val) s ⟨u,hu,eq y⟩
  have inc (v : ℝ) (hv : v ∈ Ico s₀ T) (u : ℝ) (hu : u ∈ Icc s₀ v) (y : Icc a b) :
      ‖samples a b L e t f β v y - samples a b L e t f β u y‖ ≤ (B+1)*(v-u) := by
    have mem (w) (hw : w ∈ Icc u v) : w ∈ Ico s₀ T := ⟨hu.1.trans hw.1,hw.2.trans_lt hv.2⟩
    have hh := (convex_Icc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w => samples a b L e t f β w y) (f' := fun w => samples a b L e t f γ w y)
      (C := B+1) (fun w hw => (hd w (mem w hw) y).hasDerivWithinAt) (by
        intro w hw
        have h := (norm_sub_norm_le _ _).trans (drift w (mem w hw) y γ hγ)
        exact (sub_le_iff_le_add'.mp h).trans (add_le_add (start y) (pow_le_one₀ he.le he₁)))
      (left_mem_Icc.mpr hu.2) (right_mem_Icc.mpr hu.2)
    rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)] at hh
  obtain ⟨g,hg,herr⟩ := StripNorm.uniform_trace (F := samples a b L e t f β)
    («ω» := fun x => (B+1)*x) hs (continuous_const.mul continuous_id) (mul_zero _) inc
  refine ⟨g,hg.continuous ?_,hg,herr,?_⟩
  · filter_upwards [Ico_mem_nhdsLT hs] with s h
    obtain ⟨u,hu,eq⟩ := germ s h
    have hsame : samples a b L e t f β s = samples a b L e t u β s :=
      funext fun y => (Germ.mixed_eventuallyEq e β (eq y)).self_of_nhds.symm
    rw [hsame]
    exact (Composition.smooth e β hu).continuous.comp
      (continuous_const.add (L.continuous.comp continuous_subtype_val))
  · intro y
    apply le_of_tendsto ((hg.tendsto_at y).sub
      (tendsto_const_nhds (x := samples a b L e t f β s₀ y))).norm
    filter_upwards [Ico_mem_nhdsLT hs] with s h using drift s h y β (by omega)

end MHDFourCusp.MaterialShrink
end
