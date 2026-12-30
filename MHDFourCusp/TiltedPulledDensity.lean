import MHDFourCusp.TiltedWordPool

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)

def pulledStateJet (q : Chart) (F : Point → Point) (α : Word) (x : Point) :=
  jet α (state q ∘ F) x

def pulledPositionJet (q : Chart) (F : Point → Point) (α : Word) (x : Point) :=
  jet α (q.Φ ∘ F) x

def pulledRaw (q : Chart) (F : Point → Point) (N : ℕ) (α : Word) (x : Point) :=
  StripNorm.density N α.length (q.J (F x)) (pulledStateJet q F α x)
    (pulledPositionJet q F α x)

def pulledDensity (q : Chart) (F : Point → Point) (N : ℕ) (m : ℝ) (x : Point) :=
  ∑ α ∈ Hierarchy.positive N, m^(2 * power α) * pulledRaw q F N α x

def pulledSize (q : Chart) (F : Point → Point) (N : ℕ) (m : ℝ) (x : Point) :=
  Real.sqrt (pulledDensity q F N m x)

theorem pulled_raw_geometry_and_state (q : Chart) (F : Point → Point) (x : Point)
    {N : ℕ} {m : ℝ} {α : Word} (hm : 0 < m) (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (ha : 0 < α.length) (hN : α.length ≤ N) :
    m ^ power α * ‖pulledStateJet q F α x - Frame.πH (Fin 2) State (pulledStateJet q F α x)‖
        ≤ pulledSize q F N m x ∧
    m ^ power α * (Real.sqrt (q.J (F x)) * ‖pulledStateJet q F α x‖)
        ≤ pulledSize q F N m x := by
  have hn (β : Word) : 0 ≤ m ^ (2 * power β) * pulledRaw q F N β x :=
    mul_nonneg (Real.rpow_pos_of_pos hm _).le <|
      (StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ)
  have hden : 0 ≤ pulledDensity q F N m x := Finset.sum_nonneg fun β _ => hn β
  have hterm : m ^ (2 * power α) * pulledRaw q F N α x ≤ pulledDensity q F N m x :=
    Finset.single_le_sum (f := fun β => m ^ (2 * power β) * pulledRaw q F N β x)
      (fun β _ => hn β) (positive_mem ha hN)
  have hw := (Real.rpow_pos_of_pos hm (power α)).le
  constructor
  · apply (Real.le_sqrt (mul_nonneg hw (norm_nonneg _)) hden).mpr
    rw [mul_pow, sq_weight hm.le]
    refine (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hm _).le).trans hterm
    have hg := StripNorm.geometry_sq (pulledStateJet q F α x) (pulledPositionJet q F α x)
    rw [Frame.complement] at hg ⊢
    exact hg.trans (StripNorm.base_le _ _ hJ)
  · apply (Real.le_sqrt (mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) hden).mpr
    rw [mul_pow, sq_weight hm.le, mul_pow, Real.sq_sqrt hJ]
    exact (mul_le_mul_of_nonneg_left (StripNorm.full_sq _ _ hJ hJ1)
      (Real.rpow_pos_of_pos hm _).le).trans hterm

def pulledBasePart (q : Chart) (F : Point → Point) (α : Word) (i : Index) (x : Point) : Grad Q :=
  fun j => if j = none ∧ i = none then 0 else
    pulledStateJet q F (j :: α.erase i) x -
      Frame.πH (Fin 2) State (pulledStateJet q F (j :: α.erase i) x)

def pulledStatePart (q : Chart) (F : Point → Point) (α : Word) (i : Index) (x : Point) : Grad Q :=
  fun j => if j = normalIndex ∨ (j = none ∧ i = none) then 0 else
    Frame.πH (Fin 2) State (pulledStateJet q F (j :: α.erase i) x)

theorem pulled_state_part_normal (q : Chart) (F : Point → Point) (α : Word) (i : Index) (x : Point) :
    pulledStatePart q F α i x normalIndex = 0 := by simp [pulledStatePart]

private theorem piH_norm_le (v : Q) : ‖Frame.πH (Fin 2) State v‖ ≤ ‖v‖ := by
  rw [Frame.πH_apply]
  change ‖((0 : State),(0 : Normal.Geometry (Fin 2)),v.2.2)‖ ≤ ‖v‖
  rw [Prod.norm_def,Prod.norm_def ((0 : Normal.Geometry (Fin 2)),v.2.2),norm_zero,norm_zero,
    max_eq_right (norm_nonneg _),max_eq_right (norm_nonneg _)]
  exact (norm_snd_le v.2).trans (norm_snd_le v)

theorem pulled_singleton_pools (q : Chart) (F : Point → Point) (x : Point)
    {N : ℕ} {m : ℝ} {α : Word} {i : Index}
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (ha : α.length = N) (hi : i ∈ α) :
    m ^ (power α + 3/10) * ‖pulledBasePart q F α i x‖ ≤ pulledSize q F N m x ∧
    m ^ (power α + 3/10) * (Real.sqrt (q.J (F x)) * ‖pulledStatePart q F α i x‖)
      ≤ pulledSize q F N m x := by
  have w := (Real.rpow_pos_of_pos hm (power α + 3/10)).le
  have hsmall := hmin.trans hJ
  have hj := hm.le.trans hmin
  have hs := Real.sqrt_nonneg (q.J (F x))
  constructor
  · apply weighted_pi _ w
    intro j
    by_cases hj0 : j = none ∧ i = none
    · simp [pulledBasePart, hj0, pulledSize, Real.sqrt_nonneg]
    rw [pulledBasePart, if_neg hj0]
    exact weaken hm hsmall (shift_le hi j) (norm_nonneg _)
      (pulled_raw_geometry_and_state q F x hm hj hJ (by simp) (removed hi ha).1.le).1
  · rw [← mul_assoc]
    apply weighted_pi _ (mul_nonneg w hs)
    intro j
    by_cases hj0 : j = normalIndex ∨ (j = none ∧ i = none)
    · simp [pulledStatePart, hj0, pulledSize, Real.sqrt_nonneg]
    rw [pulledStatePart, if_neg hj0]
    refine (mul_le_mul_of_nonneg_left (piH_norm_le _) (mul_nonneg w hs)).trans ?_
    rw [mul_assoc]
    exact weaken hm hsmall (shift_le hi j) (mul_nonneg hs (norm_nonneg _))
      (pulled_raw_geometry_and_state q F x hm hj hJ (by simp) (removed hi ha).1.le).2

end MHDFourCusp.MHD.PressureWord.Recovery.Product
