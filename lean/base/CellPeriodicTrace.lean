import SobolevData
import WeakCellLp

/-!
# Equality on a transverse period cell

The almost everywhere periods form an additive subgroup. In particular
they contain every integer combination of the coordinate periods. These
combinations form a countable family, so we can discard one null set
before choosing the translation that brings each point into the cell.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory Strip

variable {n : ℕ} {E : Type*}

def aePeriods (g : Point n → E) : AddSubgroup (Point n) where
  carrier := {v | ∀ᵐ x ∂volume, g (x + v) = g x}
  zero_mem' := by
    change ∀ᵐ x ∂volume, g (x + 0) = g x
    exact Eventually.of_forall fun x => by rw [add_zero]
  add_mem' := by
    intro u v hu hv
    change ∀ᵐ x ∂volume, g (x + u) = g x at hu
    change ∀ᵐ x ∂volume, g (x + v) = g x at hv
    filter_upwards [hu,(quasiMeasurePreserving_add_right volume u).ae hv] with x hx h
    rw [← add_assoc]
    exact h.trans hx
  neg_mem' := by
    intro v hv
    change ∀ᵐ x ∂volume, g (x + v) = g x at hv
    filter_upwards [(quasiMeasurePreserving_add_right volume (-v)).ae hv] with x h
    change g (x + -v + v) = g (x + -v) at h
    rw [neg_add_cancel_right] at h
    exact h.symm

theorem periodic_trace {period : Fin n → ℝ} (hp : ∀ j, 0 < period j)
    (a b : Point n) (width : ∀ j : Fin n, b j.succ - a j.succ = period j)
    (g h : Point n → E)
    (pg : ∀ j, ∀ᵐ x ∂volume, g (x + period j • (Pi.single j.succ 1 : Point n)) = g x)
    (ph : ∀ j, ∀ᵐ x ∂volume, h (x + period j • (Pi.single j.succ 1 : Point n)) = h x)
    (out : ∀ᵐ x ∂volume, x 0 ∉ Icc (a 0) (b 0) → g x = h x)
    (eq : (fun z : Icc a b => g z.val) =ᵐ[Cell.cellVolume a b] fun z => h z.val) :
    g =ᵐ[volume] h := by
  have cell : ∀ᵐ x ∂volume, x ∈ Icc a b → g x = h x :=
    (ae_restrict_iff' measurableSet_Icc).mp
      ((ae_restrict_iff_subtype (p := fun x => g x = h x) measurableSet_Icc).mpr eq)
  let v := fun j : Fin n => period j • (Pi.single j.succ 1 : Point n)
  let shift := fun k : Fin n → ℤ => ∑ j, k j • v j
  have shift_period (u : Point n → E) (per : ∀ j, ∀ᵐ x ∂volume, u (x + v j) = u x)
      (k : Fin n → ℤ) : ∀ᵐ x ∂volume, u (x + -shift k) = u x := by
    change -shift k ∈ aePeriods u
    exact (aePeriods u).neg_mem ((aePeriods u).sum_mem fun j _ =>
      (aePeriods u).zsmul_mem (per j) (k j))
  have all : ∀ᵐ x ∂volume, ∀ k : Fin n → ℤ, x - shift k ∈ Icc a b → g x = h x := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [shift_period g pg k,shift_period h ph k,
      (quasiMeasurePreserving_add_right volume (-shift k)).ae cell] with x hg hh here
    intro hx
    exact hg.symm.trans ((here hx).trans hh)
  filter_upwards [all,out] with x hx outside
  by_cases inside : x 0 ∈ Icc (a 0) (b 0)
  · let k := fun j : Fin n => ⌊(x j.succ - a j.succ) / period j⌋
    have bounds (i : Fin (n+1)) : a i ≤ (x - shift k) i ∧ (x - shift k) i ≤ b i := by
      cases i using Fin.cases with
      | zero =>
        have fixed : shift k 0 = 0 := by simp [shift,v,Finset.sum_apply,Pi.single_apply]
        rw [Pi.sub_apply,fixed,sub_zero]
        exact inside
      | succ j =>
        have coord : shift k j.succ = (k j : ℝ) * period j := by
          simp [shift,v,Finset.sum_apply,Pi.single_apply,mul_comm]
        have low : (k j : ℝ) * period j ≤ x j.succ - a j.succ :=
          (le_div_iff₀ (hp j)).mp (Int.floor_le _)
        have high : x j.succ - a j.succ < ((k j : ℝ) + 1) * period j :=
          (div_lt_iff₀ (hp j)).mp (Int.lt_floor_add_one _)
        rw [Pi.sub_apply,coord]
        constructor <;> linarith only [low,high,width j]
    exact hx k ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩
  · exact outside inside

end Cusp.Cartesian
