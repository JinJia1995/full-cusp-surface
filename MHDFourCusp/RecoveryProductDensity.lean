import MHDFourCusp.RecoveryProductTerms

/-!
# Pointwise norm supplied by the pressure hierarchy

The density is the sum of the original positive-order squares. In
particular, it has no undifferentiated constant. Geometry is estimated
directly. Removing √J from a state derivative is accounted for once,
after applying the product estimate.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart)
open scoped ContDiff

def density (q : Chart) (N : ℕ) (m : ℝ) (x : Point) :=
  ∑ α ∈ Hierarchy.positive N, m ^ (2 * power α) * Hierarchy.raw q N α x

def size (q : Chart) (N : ℕ) (m : ℝ) (x : Point) := Real.sqrt (density q N m x)

/-- The shorter factor of every split uses this bound. The spacing
slope is required only for derivatives in the three spatial directions. -/
structure Low (q : Chart) (N : ℕ) (m U : ℝ) (x : Point) : Prop where
  sup : ∀ α : Word, 2 * α.length ≤ N + 1 → m ^ low α * ‖jet α (state q) x‖ ≤ U
  slope : ∀ i : Index, i ≠ none → |step i q.J x| ≤ U * Real.sqrt (q.J x)

structure Data (q : Chart) (N : ℕ) (m U : ℝ) (x : Point) : Prop extends Low q N m U x where
  smooth : Smooth q x
  one : 1 ≤ U
  pos : 0 < m
  spacing : m ≤ q.J x
  upper : q.J x ≤ 1

variable {q : Chart} {N : ℕ} {m U : ℝ} {x : Point} {α β : Word}

theorem sq_weight (hm : 0 ≤ m) (s : ℝ) : (m ^ s)^2 = m ^ (2*s) := by
  rw [← Real.rpow_mul_natCast hm,mul_comm s]
  norm_num

theorem positive_mem (hp : 0 < α.length) (hn : α.length ≤ N) :
    α ∈ Hierarchy.positive N := by
  rcases hn.eq_or_lt with he | he
  · exact Finset.mem_union_right _ (StripNorm.mem_topWords.mpr he)
  exact Finset.mem_union_left _ (Finset.mem_erase.mpr
    ⟨List.ne_nil_of_length_pos hp,StripNorm.mem_lowWords.mpr he⟩)

theorem low_singleton (i : Index) : low [i] = 0 := by
  rw [low,max_eq_left]
  have h := degree_hi [i]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one] at h
  linarith

namespace Data
variable (h : Data q N m U x)
include h

theorem small : m ≤ 1 := h.spacing.trans h.upper
theorem nonneg : 0 ≤ U := zero_le_one.trans h.one

theorem density_nonneg : 0 ≤ density q N m x :=
  Finset.sum_nonneg fun α _ => mul_nonneg
    (Real.rpow_pos_of_pos h.pos _).le (Hierarchy.raw_pos h.smooth N α)

theorem size_sq : size q N m x ^ 2 = density q N m x :=
  Real.sq_sqrt h.density_nonneg

theorem column (hp : 0 < α.length) (hn : α.length ≤ N) :
    m ^ (2 * power α) * Hierarchy.raw q N α x ≤ density q N m x :=
  Finset.single_le_sum (f := fun β => m ^ (2 * power β) * Hierarchy.raw q N β x)
    (fun β _ => mul_nonneg (Real.rpow_pos_of_pos h.pos _).le
      (Hierarchy.raw_pos h.smooth N β)) (positive_mem hp hn)

theorem geometry (hp : 0 < α.length) (hn : α.length ≤ N) :
    m ^ power α * ‖geometric q α x‖ ≤ size q N m x := by
  apply (Real.le_sqrt (mul_nonneg (Real.rpow_pos_of_pos h.pos _).le (norm_nonneg _))
    h.density_nonneg).mpr
  rw [mul_pow,sq_weight h.pos.le]
  refine (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos h.pos _).le).trans (h.column hp hn)
  have hg := StripNorm.geometry_sq (jet α (state q) x) (jet α q.Φ x)
  rw [Frame.complement] at hg
  exact hg.trans (StripNorm.base_le _ _ h.smooth.valid.positive.le)

theorem state_jet (hp : 0 < α.length) (hn : α.length ≤ N) :
    m ^ power α * (Real.sqrt (q.J x) * ‖jet α (state q) x‖) ≤ size q N m x := by
  apply (Real.le_sqrt (mul_nonneg (Real.rpow_pos_of_pos h.pos _).le
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) h.density_nonneg).mpr
  rw [mul_pow,sq_weight h.pos.le,mul_pow,Real.sq_sqrt h.smooth.valid.positive.le]
  exact (mul_le_mul_of_nonneg_left (Hierarchy.raw_controls h.smooth h.upper N α)
    (Real.rpow_pos_of_pos h.pos _).le).trans (h.column hp hn)

theorem tame : Tame N m (size q N m x / Real.sqrt (q.J x)) U (state q) x := by
  intro α hn
  refine ⟨h.sup α, fun hp => ?_⟩
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr h.smooth.valid.positive)).mpr
  rw [mul_assoc,mul_comm ‖_‖]
  exact (h.state_jet hp hn).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h.one)

theorem first (hn : 1 ≤ N) (i : Index) : ‖gradient (state q) x i‖ ≤ U := by
  have hh := h.sup [i] (by simp;omega)
  rw [low_singleton,Real.rpow_zero,one_mul] at hh
  exact hh

theorem gradient_bound (hn : 1 ≤ N) : ‖gradient (state q) x‖ ≤ U :=
  (pi_norm_le_iff_of_nonneg h.nonneg).mpr (h.first hn)

theorem spacing_sqrt : m ^ ((1:ℝ)/2) ≤ Real.sqrt (q.J x) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt h.spacing

/-- From a short product to the weight of the fine row. -/
theorem short_gain {a C : ℝ} (ha : 0 ≤ a)
    (he : m ^ (power α - 3/5) * a ≤ C * (size q N m x / Real.sqrt (q.J x))) :
    m ^ (power α + 3/10) * a ≤ C * size q N m x := by
  rw [← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr h.smooth.valid.positive)] at he
  refine weaken h.pos h.small
    (show power α - 3/5 + (1:ℝ)/2 ≤ power α + 3/10 by linarith) ha ?_
  rw [Real.rpow_add h.pos,mul_right_comm]
  exact (mul_le_mul_of_nonneg_left h.spacing_sqrt
    (mul_nonneg (Real.rpow_pos_of_pos h.pos _).le ha)).trans he

end Data
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
