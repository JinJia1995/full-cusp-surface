import MHDFourCusp.TiltedMovingSoftClock
import MHDFourCusp.RecoveryProductPower

/-!
# A finite descent of the exponent and the available order

Each step discards just one order. At the last step the product
of the remaining order and the exponent can be made small before
choosing the amplitude. All adjacent squared costs use the same
integrable rate.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
open Cusp Set
open Recovery.Product (power degree power_eq degree_hi)

variable {a b r m x K : ℝ} {n N : ℕ} {α β : Word}

def level (N n : ℕ) := ((n:ℝ)/N)^((1:ℝ)/100)

theorem level_mem (hn : 0 < n) (hN : n ≤ N) : level N n ∈ Ioc 0 1 := by
  have hh : 0 < (N:ℝ) := by exact_mod_cast hn.trans_le hN
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have q : (n:ℝ)/N ≤ 1 := (div_le_one hh).mpr (by exact_mod_cast hN)
  exact ⟨Real.rpow_pos_of_pos (div_pos p hh) _,Real.rpow_le_one (by positivity) q (by norm_num)⟩

theorem level_top (hn : 0 < n) : level n n = 1 := by
  simp [level,div_self (by positivity : (n:ℝ) ≠ 0)]

theorem level_mono (hn : 0 < n) (hN : n+1 ≤ N) :
    level N n ≤ level N (n+1) := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) pos.le) (by norm_num)

theorem level_adjacent (hn : 0 < n) (hN : n+1 ≤ N) :
    (level N (n+1) - level N n) * n ≤ level N n / 100 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have H : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let u := (1:ℝ) / (100*n)
  have hu : 0 < u := by unfold u; positivity
  have aux := one_add_mul_le_pow (a:=u) (by linarith only [hu]) 100
  have first : (↑(n+1):ℝ)/N ≤ ((n:ℝ)/N)*(1+u)^100 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ (n:ℝ)/N))
    unfold u
    push_cast
    apply le_of_eq
    field_simp
    ring
  have step := Real.rpow_le_rpow (by positivity) first (by norm_num : (0:ℝ) ≤ 1/100)
  have trunc : ((1+u)^100)^((1:ℝ)/100) = 1+u := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ 1+u),
      show (↑(100:ℕ):ℝ)*(1/100) = 1 by norm_num,Real.rpow_one]
  rw [Real.mul_rpow (by positivity : 0 ≤ (n:ℝ)/N) (by positivity),trunc] at step
  change level N (n+1) ≤ level N n * (1+u) at step
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_right step (level N n)) h.le).trans_eq ?_
  unfold u
  field_simp
  ring

theorem level_choice (hn : 0 < n) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ n ≤ N ∧ (level N n) * n ≤ 1/10 := by
  let A : ℕ := 10*n
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have p : 0 < (A:ℝ) := by unfold A; positivity
  let N := max L (n*A^100)
  have large : n*A^100 ≤ N := le_max_right _ _
  have large' : (n:ℝ)*(A:ℝ)^100 ≤ N := by exact_mod_cast large
  have lower : n ≤ N := le_trans (Nat.le_mul_of_pos_right n (pow_pos (by unfold A; omega) _)) large
  have H : 0 < (N:ℝ) := by exact_mod_cast hn.trans_le lower
  refine ⟨N,le_max_left _ _,lower,?_⟩
  have u : (n:ℝ)/N ≤ ((A:ℝ)⁻¹)^100 := by
    rw [inv_pow,← one_div]
    exact (div_le_div_iff₀ H (by positivity)).mpr (by rwa [one_mul])
  have c := Real.rpow_le_rpow (by positivity) u (by norm_num : (0:ℝ) ≤ 1/100)
  rw [← Real.rpow_natCast (x := (A:ℝ)⁻¹),
    ← Real.rpow_mul (by positivity : 0 ≤ (A:ℝ)⁻¹),
    show (↑(100:ℕ):ℝ)*(1/100) = 1 by norm_num,Real.rpow_one] at c
  refine (mul_le_mul_of_nonneg_right c h.le).trans_eq ?_
  unfold A
  push_cast
  field_simp
  ring

theorem power_cap (h : α.length ≤ n+1) (hn : 0 < n) :
    power α ≤ 12/5*(n:ℝ) := by
  have cap : (α.length:ℝ) ≤ (2:ℝ)*n := by exact_mod_cast (show α.length ≤ 2*n by omega)
  rw [Recovery.Product.power_eq]
  exact max_le (by positivity) (by linarith only [cap,Recovery.Product.degree_hi α])

theorem square_step (hn : 0 < n) (hN : n+1 ≤ N)
    (u : α.length ≤ n+1) (v : β.length ≤ n+1) :
    (level N (n+1) - level N n) * (power α + power β) ≤ level N n / 20 := by
  have le := add_le_add (power_cap u hn) (power_cap v hn)
  have nonneg := sub_nonneg.mpr (level_mono hn hN)
  have positive := (level_mem hn (by omega : n ≤ N)).1
  linarith only [mul_le_mul_of_nonneg_left le nonneg,level_adjacent hn hN,positive]

theorem square_cost (hn : 0 < n) (hN : n+1 ≤ N)
    (u : α.length ≤ n+1) (v : β.length ≤ n+1)
    (hm : 0 < m) (hr : m ≤ r) (hr₁ : r ≤ 1) (hx : x ≤ 9/10) :
    let A := base (level N n) r m
    let B := base (level N (n+1)) r m
    A^(-x) * (A/m) * (A/B)^(power α + power β) ≤ rate (level N n) r m :=
  transfer (level_mem hn (by omega : n ≤ N)) hm hr hr₁ hx (square_step hn hN u v)

theorem transverse_cost (hn : 0 < n) (hN : n+1 ≤ N) (v : β.length ≤ n+1)
    (order : power β ≤ power α + 9/10)
    (hm : 0 < m) (hr : m ≤ r) (hr₁ : r ≤ 1) :
    let A := base (level N n) r m
    let B := base (level N (n+1)) r m
    A^(power α) ≤ rate (level N n) r m * B^(power β) := by
  intro A B
  have ha := level_mem hn (by omega : n ≤ N)
  have ap := base_pos (level N n) (hm.trans_le hr) hm
  have bp := base_pos (level N (n+1)) (hm.trans_le hr) hm
  have le := (upper ha.1.le hm hr).trans hr₁
  have h0 : (level N (n+1)-level N n)*power β ≤ level N n / 20 := by
    have step := square_step hn hN (α:=[]) (by simp) v
    simpa only [show power [] = 0 by norm_num [Recovery.Product.power_eq,Recovery.Product.degree,Weights.degree],
      zero_add] using step
  have price : A^(-((9:ℝ)/10))*(A/m)*(A/B)^(power β) ≤ rate (level N n) r m :=
    transfer ha hm hr hr₁ le_rfl h0
  have one : 1 ≤ A/m := (one_le_div hm).mpr (lower ha.2 hm hr)
  have bound : A^(-((9:ℝ)/10))*(A/B)^(power β) ≤ rate (level N n) r m :=
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.rpow_nonneg ap.le _) one)
      (Real.rpow_nonneg (div_nonneg ap.le bp.le) _)).trans price
  rw [Real.div_rpow ap.le bp.le,← mul_div_assoc,← Real.rpow_add ap] at bound
  exact (Real.rpow_le_rpow_of_exponent_ge ap le (show -((9:ℝ)/10)+power β ≤ power α by
    linarith only [order])).trans ((div_le_iff₀ (Real.rpow_pos_of_pos bp _)).mp bound)

#print axioms level_choice
#print axioms square_cost
#print axioms transverse_cost
end MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
end

