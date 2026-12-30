import MHDFourCusp.TiltedChartCubic
import BranchInverse

/-!
# Normal signs on the faces of a pressure cell

On each fibre positive curvature makes the first derivative increasing.
Comparing a low section with the two walls gives strict signs there, with
no minimizer or quantitative lower bound on the curvature required.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open Top.Joint.Fiber (atLabel)
open PressureRows (db)
open scoped ContDiff

private theorem fibre_signs {m M l : ℝ} {f d b : ℝ → ℝ}
    (first : ∀ x ∈ Icc m M, HasDerivAt f (d x) x)
    (second : ∀ x ∈ Icc m M, HasDerivAt d (b x) x)
    (pos : ∀ x ∈ Icc m M, 0 < b x)
    (hl : l ∈ Icc m M) (left : f l < f m) (right : f l < f M) :
    d m < 0 ∧ 0 < d M := by
  have mono := (FromGraph.branch_strict second pos).monotoneOn
  have lo := left_mem_Icc.mpr (hl.1.trans hl.2)
  have hi := right_mem_Icc.mpr (hl.1.trans hl.2)
  constructor
  · have lt := lt_of_le_of_ne hl.1 (fun eq => left.ne (congrArg f eq.symm))
    obtain ⟨x,hx,sec⟩ := FromGraph.branch_secant first lo hl lt
    apply lt_of_not_ge
    intro bad
    have sign : 0 ≤ d x := bad.trans (mono lo hx hx.1)
    exact not_lt_of_ge ((mul_nonneg sign (sub_nonneg.mpr hl.1)).trans_eq sec.symm)
      (sub_neg.mpr left)
  · have lt := lt_of_le_of_ne hl.2 (fun eq => right.ne (congrArg f eq))
    obtain ⟨x,hx,sec⟩ := FromGraph.branch_secant first hl hi lt
    apply lt_of_not_ge
    intro bad
    have sign : d x ≤ 0 := (mono hx hi hx.2).trans bad
    exact not_lt_of_ge (sec.trans_le (mul_nonpos_of_nonpos_of_nonneg sign (sub_nonneg.mpr hl.2)))
      (sub_pos.mpr right)

variable {a b : Strip.Point 2} {s l : ℝ} {J : Point → ℝ}

/-- The two secants used here have the same transverse labels. -/
theorem spacing_signs_strict
    (smooth : ∀ y : Icc a b, ContDiffAt ℝ ∞ J (atLabel s y))
    (bend : ∀ y : Icc a b, 0 < step (some 0) (step (some 0) J) (atLabel s y))
    (hl : l ∈ Icc (a 0) (b 0))
    (sep : ∀ y z : Icc a b, y.val 0 = l → (z.val 0 = a 0 ∨ z.val 0 = b 0) →
      (∀ j : Fin 2, y.val j.succ = z.val j.succ) → J (atLabel s y) < J (atLabel s z))
    (y : Icc a b) :
    (y.val 0 = a 0 → step (some 0) J (atLabel s y) < 0) ∧
    (y.val 0 = b 0 → 0 < step (some 0) J (atLabel s y)) := by
  let z : ℝ → Strip.Point 2 := fun x => Fin.cases x (fun j => y.val j.succ)
  let p := fun x => atLabel s (z x)
  have mem (x) (hx : x ∈ Icc (a 0) (b 0)) : z x ∈ Icc a b := by
    constructor <;> intro k <;> cases k using Fin.cases with
    | zero => first | exact hx.1 | exact hx.2
    | succ j => first | exact y.property.1 j.succ | exact y.property.2 j.succ
  have line (x : ℝ) : HasDerivAt p db x := by
    have eq : p = fun r : ℝ => p 0 + r • db := by
      funext r
      have move : z r = z 0 + r • (Pi.single 0 1 : Strip.Point 2) := by
        funext k
        cases k using Fin.cases <;> simp [z,Pi.single_apply]
      rw [show p r = atLabel s (z r) from rfl,move,atLabel,map_add,map_smul,
        Cartesian.spatial_single,← add_assoc]
      rfl
    rw [eq]
    simpa only [one_smul] using ((hasDerivAt_id' x).smul_const db).const_add (p 0)
  let d := step (some 0) J
  let c := step (some 0) d
  have first (x) (hx : x ∈ Icc (a 0) (b 0)) : HasDerivAt (J ∘ p) (d (p x)) x :=
    ((smooth ⟨_,mem x hx⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x (line x)
  have second (x) (hx : x ∈ Icc (a 0) (b 0)) : HasDerivAt (d ∘ p) (c (p x)) x :=
    ((step_smooth (smooth ⟨_,mem x hx⟩) (some 0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      x (line x)
  have low (x) (hx : x ∈ Icc (a 0) (b 0)) (endpt : x = a 0 ∨ x = b 0) :
      J (p l) < J (p x) :=
    sep ⟨_,mem _ hl⟩ ⟨_,mem x hx⟩ rfl endpt (fun _ => rfl)
  have signs := fibre_signs (f := J ∘ p) (d := d ∘ p) (b := c ∘ p) first second
    (fun x hx => bend ⟨_,mem x hx⟩) hl
    (low _ (left_mem_Icc.mpr (hl.1.trans hl.2)) (Or.inl rfl))
    (low _ (right_mem_Icc.mpr (hl.1.trans hl.2)) (Or.inr rfl))
  have base : p (y.val 0) = atLabel s y := by
    apply congrArg (atLabel s)
    funext k
    cases k using Fin.cases <;> rfl
  constructor
  · intro h
    rw [← base,h]; exact signs.1
  · intro h
    rw [← base,h]; exact signs.2

theorem spacing_signs
    (smooth : ∀ y : Icc a b, ContDiffAt ℝ ∞ J (atLabel s y))
    (bend : ∀ y : Icc a b, 0 < step (some 0) (step (some 0) J) (atLabel s y))
    (hl : l ∈ Icc (a 0) (b 0))
    (sep : ∀ y z : Icc a b, y.val 0 = l → (z.val 0 = a 0 ∨ z.val 0 = b 0) →
      J (atLabel s y) < J (atLabel s z)) :
    (∀ y : Icc a b, y.val 0 = a 0 → step (some 0) J (atLabel s y) ≤ 0) ∧
    (∀ y : Icc a b, y.val 0 = b 0 → 0 ≤ step (some 0) J (atLabel s y)) := by
  have sign := spacing_signs_strict smooth bend hl (fun y z hy hz _ => sep y z hy hz)
  exact ⟨fun y h => ((sign y).1 h).le,fun y h => ((sign y).2 h).le⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.spacing_signs

