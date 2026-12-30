import MHDFourCusp.HighAffinePhysical

/-!
# The diagonal dilation of the pressure variables

An occurrence of the label contributes r/j. The three other letters
contribute r. The change of units of a position contributes r⁻¹,
and the subtraction of its value at the center removes the zeroth word.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology
open MHD MHD.PressureWord
open MHD.PressureRows (label db)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Point} {f : Point → E} {Φ : Point → ℝ}

@[simp] theorem rescale_zero (p : Point) (r j : ℝ) : rescale p r j 0 = p := by
  simp [rescale]

theorem rescale_smooth (p : Point) (r j : ℝ) : ContDiff ℝ ∞ (rescale p r j) :=
  (contDiff_const.add (contDiff_const.smul contDiff_id)).add
    ((contDiff_const.mul label.contDiff).smul contDiff_const)

theorem height_smooth (hΦ : ContDiffAt ℝ ∞ Φ p) (r j : ℝ) :
    ContDiffAt ℝ ∞ (height p r j Φ) 0 := by
  have hd : ContDiffAt ℝ ∞ Φ (rescale p r j 0) := by simpa
  exact contDiffAt_const.mul
    ((hd.comp 0 (rescale_smooth p r j).contDiffAt).sub contDiffAt_const)

@[simp] theorem height_zero (p : Point) (r j : ℝ) (Φ : Point → ℝ) :
    height p r j Φ 0 = 0 := by simp [height]

def axisFactor (r j : ℝ) (i : Index) := if i = normalIndex then r/j else r

theorem rescale_step (p h : Point) (r j : ℝ) (i : Index) :
    step i (rescale p r j) h = axisFactor r j i • Cartesian.e i := by
  let L : Point →L[ℝ] Point :=
    r • ContinuousLinearMap.id ℝ Point + ((r/j-r) • label).smulRight db
  have he : rescale p r j = fun y => p + L y := by
    funext y
    change p + r • y + ((r/j-r)*label y) • db =
      p + (r • y + ((r/j-r)*label y) • db)
    rw [add_assoc]
  change fderiv ℝ (rescale p r j) h (Cartesian.e i) = _
  rw [he,((L.hasFDerivAt (x := h)).const_add p).fderiv]
  change r • Cartesian.e i + ((r/j-r)*label (Cartesian.e i)) • db = _
  by_cases hi : i = normalIndex
  · subst i
    have hb : Cartesian.e normalIndex = db := rfl
    rw [hb,PressureRows.label_b,mul_one,← add_smul,add_sub_cancel,axisFactor,if_pos rfl]
  · have hb : label (Cartesian.e i) = 0 := by
      change Cartesian.e i normalIndex = 0
      exact Pi.single_eq_of_ne (Ne.symm hi) _
    rw [hb,mul_zero,zero_smul,add_zero,axisFactor,if_neg hi]

def wordFactor (r j : ℝ) (α : Word) := r^α.length / j^(α.count normalIndex)

theorem wordFactor_eq (r j : ℝ) (α : Word) :
    (α.map (axisFactor r j)).prod = wordFactor r j α := by
  induction α with
  | nil => simp [wordFactor]
  | cons i β ih =>
    rw [List.map_cons,List.prod_cons,ih,axisFactor,wordFactor,wordFactor,List.length_cons]
    by_cases hi : i = normalIndex
    · subst i
      rw [if_pos rfl,List.count_cons_self,pow_succ,pow_succ,div_mul_div_comm,
        mul_comm r,mul_comm j]
    rw [if_neg hi,List.count_cons_of_ne hi,pow_succ',mul_div_assoc]

theorem jet_rescale (hf : ContDiffAt ℝ ∞ f p) (r j : ℝ) (α : Word) :
    jet α (f ∘ rescale p r j) 0 = wordFactor r j α • jet α f p := by
  have hd : ContDiffAt ℝ ∞ f (rescale p r j 0) := by simpa
  rw [jet_diagonal (rescale_smooth p r j) (fun y => rescale_step p y r j) hd,
    wordFactor_eq,rescale_zero]

theorem jet_height (hΦ : ContDiffAt ℝ ∞ Φ p) (r j : ℝ) {α : Word}
    (hα : 0 < α.length) :
    jet α (height p r j Φ) 0 = r⁻¹ * wordFactor r j α * jet α Φ p := by
  have hd : ContDiffAt ℝ ∞ Φ (rescale p r j 0) := by simpa
  have hg := hd.comp 0 (rescale_smooth p r j).contDiffAt
  change jet α (fun y => r⁻¹ • ((Φ ∘ rescale p r j) y - Φ p)) 0 = _
  rw [jet_smul (hg.sub (contDiffAt_const (c := Φ p))),jet_centered hg _ hα,
    jet_rescale hΦ,smul_smul,smul_eq_mul]

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
