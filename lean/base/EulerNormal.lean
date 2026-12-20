import EulerSymbols

/-!
# The graph normal and the acoustic polarization

The spatial graph normal is (1,−k). Its length is at least one, so
the normalization of its spatial part is defined for every slope.
The scalar component of the polarization is −s. Applying the fixed
label functional therefore gives s², which is one on either branch.
-/
namespace Cusp.Euler

variable {n : ℕ}

theorem len_pos (k : Fin n → ℝ) : 0 < len k :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem len_sq (k : Fin n → ℝ) : len k ^ 2 = 1 + ∑ i, (k i)^2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _))

@[simp] theorem len_zero (n : ℕ) : len (0 : Fin n → ℝ) = 1 := by
  simp [len]

@[simp] theorem normal_none (k : Fin n → ℝ) : normal k none = 0 := by
  change proj none (normal k) = 0
  rw [normal,map_sub,map_sum]
  simp [map_smul]

@[simp] theorem normal_zero (k : Fin n → ℝ) : normal k (some 0) = 1 := by
  change proj (some 0) (normal k) = 1
  rw [normal,map_sub,map_sum]
  simp [map_smul,fun i : Fin n => (Fin.succ_ne_zero i).symm]

@[simp] theorem normal_succ (k : Fin n → ℝ) (i : Fin n) : normal k (some i.succ) = -k i := by
  change proj (some i.succ) (normal k) = -k i
  rw [normal,map_sub,map_sum]
  simp [map_smul]

@[simp] theorem pol_none (s : ℝ) (p : State n × (Fin n → ℝ)) : pol s p none = -s := by
  change proj none (pol s p) = -s
  rw [pol,map_sub,map_smul,map_smul]
  simp

@[simp] theorem pol_zero (s : ℝ) (p : State n × (Fin n → ℝ)) :
    pol s p (some 0) = -(len p.2)⁻¹ := by
  change proj (some 0) (pol s p) = _
  rw [pol,map_sub,map_smul,map_smul]
  simp

@[simp] theorem pol_succ (s : ℝ) (p : State n × (Fin n → ℝ)) (i : Fin n) :
    pol s p (some i.succ) = (len p.2)⁻¹ * p.2 i := by
  change proj (some i.succ) (pol s p) = _
  rw [pol,map_sub,map_smul,map_smul]
  simp

theorem normalized {s : ℝ} (hs : s^2 = 1) (κ : ℝ) (p : State n × (Fin n → ℝ)) :
    (symbols n κ s).ℓ (pol s p) = 1 := by
  change -s * pol s p none = 1
  rw [pol_none,neg_mul_neg,← sq,hs]

end Cusp.Euler
