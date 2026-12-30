import MHDFourCusp.HighUnits

/-!
# Differentiating in centered physical coordinates

For a diagonal change of variables, every letter of an ordered word
contributes its own scale factor. The physical dilation has the same
factor for all letters. The subtraction used to center the signal
disappears as soon as the word is nonempty.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology
open MHD MHD.PressureWord
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z h : Point} {r j ε : ℝ} {U : Point → State} {f : Point → E}

theorem jet_smul (hf : ContDiffAt ℝ ∞ f h) (s : ℝ) (α : Word) :
    jet α (fun y => s • f y) h = s • jet α f h :=
  jet_linear hf (s • ContinuousLinearMap.id ℝ E) α

theorem jet_centered (hf : ContDiffAt ℝ ∞ f h) (a : E)
    {α : Word} (hα : 0 < α.length) :
    jet α (fun y => f y - a) h = jet α f h := by
  cases α with
  | nil => exact False.elim (by simp at hα)
  | cons i β =>
    have he : step i (fun y => f y - a) =ᶠ[𝓝 h] step i f := by
      filter_upwards [((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
        (by simp))] with y hy
      exact DFunLike.congr_fun ((hy.differentiableAt le_rfl).hasFDerivAt.sub_const a).fderiv _
    rw [jet_cons,jet_cons]
    exact (jet_congr he β).self_of_nhds

theorem jet_diagonal {A : Point → Point} {d : Index → ℝ}
    (ha : ContDiff ℝ ∞ A) (hd : ∀ y i, step i A y = d i • Cartesian.e i)
    (hf : ContDiffAt ℝ ∞ f (A h)) (α : Word) :
    jet α (f ∘ A) h = (α.map d).prod • jet α f (A h) := by
  induction α generalizing f with
  | nil => rw [List.map_nil,List.prod_nil,one_smul]; rfl
  | cons i β ih =>
    have he : step i (f ∘ A) =ᶠ[𝓝 h] fun y => d i • (step i f ∘ A) y := by
      have ht := (ha.continuous.tendsto h).eventually
        ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
      filter_upwards [ht] with y hy
      change fderiv ℝ (f ∘ A) y (Cartesian.e i) = _
      rw [fderiv_comp y (hy.differentiableAt le_rfl) (ha.differentiable (by simp) y),
        ContinuousLinearMap.comp_apply]
      change fderiv ℝ f (A y) (step i A y) = _
      rw [hd,map_smul]
      rfl
    have hg := step_smooth hf i
    rw [jet_cons,jet_cons,(jet_congr he β).self_of_nhds,
      jet_smul (hg.comp h ha.contDiffAt),ih hg,List.map_cons,List.prod_cons,mul_smul]

theorem physical_step (hU : DifferentiableAt ℝ U (z+r • h)) (i : Index) :
    step i (physical z r U) h = r • step i U (z+r • h) := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) h).const_smul r).const_add z
  change fderiv ℝ (U ∘ fun y => z + r • id y) h (Cartesian.e i) = _
  rw [fderiv_comp h hU hd.differentiableAt,hd.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,map_smul]
  rfl

theorem signal_step (hr : 0 < r) (hU : DifferentiableAt ℝ U (z+r • h)) (i : Index) :
    step i (signal z r j ε U) h = (j/ε) • step i U (z+r • h) := by
  have hp : DifferentiableAt ℝ (physical z r U) h :=
    hU.comp h (((hasFDerivAt_id (𝕜 := ℝ) h).const_smul r).const_add z).differentiableAt
  have hd := (hp.hasFDerivAt.sub_const (U z)).const_smul (j/(r*ε))
  change fderiv ℝ (fun y => (j/(r*ε)) • (physical z r U y - U z)) h (Cartesian.e i) = _
  rw [hd.fderiv,ContinuousLinearMap.smul_apply]
  change (j/(r*ε)) • step i (physical z r U) h = _
  rw [physical_step hU,smul_smul,div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ hr.ne']

theorem physical_smooth (hU : ContDiffAt ℝ ∞ U z) (r : ℝ) :
    ContDiffAt ℝ ∞ (physical z r U) 0 := by
  have hd : ContDiffAt ℝ ∞ U (z+r • (0 : Point)) := by simpa
  exact hd.comp 0 (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id))

theorem signal_smooth (hU : ContDiffAt ℝ ∞ U z) (r j ε : ℝ) :
    ContDiffAt ℝ ∞ (signal z r j ε U) 0 :=
  contDiffAt_const.smul ((physical_smooth hU r).sub contDiffAt_const)

theorem augmented_smooth (hU : ContDiffAt ℝ ∞ U z) (r j ε : ℝ) :
    ContDiffAt ℝ ∞ (augmented z r j ε U) 0 :=
  (physical_smooth hU r).prodMk (signal_smooth hU r j ε)

theorem jet_physical (hU : ContDiffAt ℝ ∞ U z) (r : ℝ) (α : Word) :
    jet α (physical z r U) 0 = r^α.length • jet α U z := by
  let A := fun y : Point => z + r • y
  have ha : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_const.smul contDiff_id)
  have hd (y : Point) (i : Index) : step i A y = r • Cartesian.e i :=
    DFunLike.congr_fun (((hasFDerivAt_id y).const_smul r).const_add z).fderiv _
  have h₀ : A 0 = z := by simp [A]
  have hm := jet_diagonal (d := fun _ => r) ha hd (h := 0)
    (f := U) (by rw [h₀]; exact hU) α
  rw [h₀] at hm
  have hp : (α.map (fun _ => r)).prod = r^α.length := by
    induction α with
    | nil => simp
    | cons i β ih => simp [ih,pow_succ']
  rw [hp] at hm
  exact hm

theorem jet_signal (hU : ContDiffAt ℝ ∞ U z) (r j ε : ℝ) {α : Word} (hα : 0 < α.length) :
    jet α (signal z r j ε U) 0 = (j/(r*ε) * r^α.length) • jet α U z := by
  have hd := physical_smooth hU r
  unfold signal
  rw [jet_smul (hd.sub (contDiffAt_const (c := U z))),
    jet_centered hd _ hα,jet_physical hU,mul_smul]

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
