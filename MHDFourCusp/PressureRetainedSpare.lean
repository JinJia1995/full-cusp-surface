import MHDFourCusp.PressureProduct
import MHDFourCusp.PressureGain
import MHDFourCusp.RetainedArithmetic

/-! The high–high product with one factor left in the lower column norm. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Products
open Cusp Chain Weights Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Point}
  {α : Word} {q : Point → E} {N : ℕ} {m B T : ℝ}
  {ι : Type} [DecidableEq ι] {S : Finset ι} {β : ι → Word} {i : ι}

theorem retained_spare (h : Sup N m B q x) (hm : 0 < m) (ho : m ≤ 1)
    (hh : 2 ≤ S.card) (hn : α.length ≤ N)
    (hl : ∑ j ∈ S, (β j).length ≤ α.length+1)
    (ht : ∑ j ∈ S, (β j).count none ≤ α.count none+1)
    (hh' : ∀ j ∈ S, 7 * sob 3 ≤ (β j).length) (hi : i ∈ S) (hT : 0 ≤ T)
    (hret : m ^ power (β i) * ‖jet (β i) q x‖ ≤ T) :
    m ^ power α * (∏ j ∈ S, ‖jet (β j) q x‖) ≤ T * B ^ (S.erase i).card * m ^ 2 := by
  let e : ι → ℝ := fun j => if j = i then power (β j) else highLoss (β j)
  have he (j : ι) (hj : j ∈ S) :
      e j ≤ DotMHD.degree (β j).length ((β j).count none)-12 := by
    have hj' : (14:ℕ) ≤ (β j).length := by simpa [sob] using hh' j hj
    have hv := DotMHD.retained_high_exponent (n := ((β j).length:ℝ))
      (t := ((β j).count none:ℝ)) (by exact_mod_cast hj') (Nat.cast_nonneg _)
    have hp : power (β j) = DotMHD.power (β j).length ((β j).count none) := by
      norm_num [power, b, s₀, sob, degree, DotMHD.power, DotMHD.degree]
    have hq : highLoss (β j) = DotMHD.relaxed (β j).length ((β j).count none) := by
      norm_num [highLoss, loss, b, s₀, sob, degree, DotMHD.relaxed, DotMHD.power, DotMHD.degree]
      <;> ring
    dsimp [e]
    split
    · rw [hp]; exact (le_max_left _ _).trans hv
    · rw [hq]; exact (le_max_right _ _).trans hv
  have hp : power α = DotMHD.power α.length (α.count none) := by
    norm_num [power, b, s₀, sob, degree, DotMHD.power, DotMHD.degree]
  have hgap := DotMHD.retained_gap S (fun j => ((β j).length:ℝ))
    (fun j => ((β j).count none:ℝ)) e
    (N := (α.length:ℝ)) (T := (α.count none:ℝ))
    (by exact_mod_cast hh) (by dsimp; exact_mod_cast hl)
    (by dsimp; exact_mod_cast ht) he
  rw [← hp] at hgap
  apply DotMHD.retain_one S (fun j => ‖jet (β j) q x‖) e hi hm ho
    (zero_le_one.trans h.one) hT (fun j _ => norm_nonneg _)
  · simpa [e] using hret
  · intro j hj
    have hkeep := Finset.mem_of_mem_erase hj
    have heq : Selection.high S (fun j => (β j).length) 3 = S :=
      Finset.filter_true_of_mem hh'
    have hr := Selection.room S (by decide : 2 ≤ 3)
      (hl.trans (Nat.add_le_add_right hn 1)) (by rw [heq]; exact hh)
      j (by rw [heq]; exact hkeep)
    simpa [e, (Finset.mem_erase.mp hj).1] using h.high _ (hh' j hkeep) hr
  · exact (show (2:ℝ) ≤ 18/5 by norm_num).trans hgap
end MHDFourCusp.MHD.PressureWord.Products
