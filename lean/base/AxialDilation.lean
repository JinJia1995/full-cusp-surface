import SmoothLift
import Embedding

/-!
# Dilation about a fixed longitudinal center

Only the first coordinate changes. In each spatial derivative the
chain rule contributes one factor of the dilation parameter for each
occurrence of the longitudinal index.
-/
namespace Cusp.Cartesian
open Chain Strip
open scoped ContDiff
noncomputable section

variable {n : ℕ} {E : Type*}

def axial (P c : ℝ) (x : Point n) : Point n :=
  fun j => if j = 0 then P+c*(x 0-P) else x j

@[simp] theorem axial_zero (P c : ℝ) (x : Point n) : axial P c x 0 = P+c*(x 0-P) := if_pos rfl

@[simp] theorem axial_succ (P c : ℝ) (x : Point n) (i : Fin n) :
    axial P c x i.succ = x i.succ := if_neg i.succ_ne_zero

theorem axial_smooth (n : ℕ) (P c : ℝ) : ContDiff ℝ ∞ (axial P c : Point n → Point n) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = 0
  · simp only [axial,if_pos h]
    exact contDiff_const.add (contDiff_const.mul
      ((ContinuousLinearMap.proj (0 : Fin (n+1)) : Point n →L[ℝ] ℝ).contDiff.sub contDiff_const))
  · simp only [axial,if_neg h]
    exact (ContinuousLinearMap.proj j : Point n →L[ℝ] ℝ).contDiff

theorem axial_period (P c : ℝ) {u : Point n → E} {v : Point n} (hv : v 0 = 0)
    (h : Function.Periodic u v) : Function.Periodic (u ∘ axial P c) v := by
  intro x
  have shift : axial P c (x+v) = axial P c x + v := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [hv]
    · simp only [axial,if_neg hi,Pi.add_apply]
  exact (congrArg u shift).trans (h _)

open FromGraph

theorem axial_direction (P c : ℝ) (x : Point n) (i : Fin (n+1)) :
    fderiv ℝ (axial P c) x (Pi.single i 1) =
      (if i = 0 then c else 1) • (Pi.single i 1 : Point n) := by
  let d := fun j : Fin (n+1) => (Pi.single j 1 : Point n)
  let b := if i = 0 then c else 1
  have eq : (axial P c) ∘ line x (d i) = line (axial P c x) (b • d i) := by
    funext s j
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [b,d,line]
        ring
      · simp [b,d,line,axial,hj,Pi.single_eq_of_ne hj]
    · by_cases hj : j = 0
      · subst j
        simp [b,d,line,hi,Pi.single_eq_of_ne (Ne.symm hi)]
      · simp [b,d,line,axial,hi,hj]
  have h := along d i ((axial_smooth n P c).differentiable (by simp) x)
  rw [eq] at h
  exact h.unique (line_deriv _ _)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mixed_axial (P c : ℝ) {u : Point n → E} (hu : ContDiff ℝ ∞ u)
    (α : List (Fin (n+1))) (x : Point n) :
    mixed (fun i => (Pi.single i 1 : Point n)) α (u ∘ axial P c) x =
      (c ^ α.count 0) • mixed (fun i => (Pi.single i 1 : Point n)) α u (axial P c x) := by
  let d := fun i : Fin (n+1) => (Pi.single i 1 : Point n)
  induction α using List.reverseRecOn generalizing x with
  | nil =>
    rw [List.count_nil,pow_zero,one_smul]
    rfl
  | append_singleton α i ih =>
    let v := mixed d α u
    have dv := (Embedding.mixed_smooth d α hu).differentiable (by simp) (axial P c x)
    have da := (axial_smooth n P c).differentiable (by simp) x
    have eq : mixed d α (u ∘ axial P c) = fun z => c ^ α.count 0 • (v ∘ axial P c) z :=
      funext ih
    rw [Embedding.mixed_append,Embedding.mixed_append,eq]
    change fderiv ℝ (fun z => c ^ α.count 0 • (v ∘ axial P c) z) x (Pi.single i 1) =
      (c ^ (α ++ [i]).count 0) • fderiv ℝ v (axial P c x) (Pi.single i 1)
    rw [fderiv_const_smul (dv.comp x da),ContinuousLinearMap.smul_apply,
      fderiv_comp x dv da,ContinuousLinearMap.comp_apply,axial_direction,map_smul,
      smul_smul,List.count_append]
    by_cases hi : i = 0
    · rw [hi,List.count_cons_self,List.count_nil,pow_succ,if_pos rfl]
    · rw [List.count_cons_of_ne hi,List.count_nil,Nat.add_zero (α.count 0),if_neg hi,mul_one]

end
end Cusp.Cartesian
