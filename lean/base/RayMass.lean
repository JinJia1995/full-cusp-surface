import CellDilation
import Pairing

/-!
# The integrable power in the averaged Taylor remainder

Contracting a cell by t² costs t to the power of the dimension in the
square integral norm. Multiplying by the Taylor weight before taking
the norm avoids division by t.
-/
namespace Cusp.Cell
open Strip Set MeasureTheory Exchange
noncomputable section

variable {n : ℕ} {a b : Point n} {F : Type*} [NormedAddCommGroup F]
  {k : ℕ} {t : ℝ}

/-- The full cell has dimension n+1. Only the inequality n+1 ≤ k
is used to compensate for the Jacobian. -/
theorem ray_size (x : Icc a b) (f : Point n → F) (hf : Continuous f)
    (hk : n+1 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) :
    t^k * size (cellVolume a b) 1
      (fun y : Icc a b => f ((1-t^2) • x.val + t^2 • y.val)) ≤
    size (cellVolume a b) 1 (fun y : Icc a b => f y.val) := by
  have hs := dilation_integral x (fun y => ‖f y‖^2) (hf.norm.pow 2)
    (fun _ => sq_nonneg _) (pow_pos ht.1 2) (pow_le_one₀ ht.1.le ht.2)
  have hj : ∀ᵐ y ∂cellVolume a b, 0 ≤ (1 : Icc a b → ℝ) y :=
    ae_of_all _ (fun _ => zero_le_one)
  have hp : (t ^ k)^2 ≤ (t^2)^(n+1) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ ht.1.le ht.2) hk
  refine le_of_sq_le_sq ?_ ?_
  rw [mul_pow, size_sq hj, size_sq hj]
  simp only [Pi.one_apply,one_mul]
  exact (mul_le_mul_of_nonneg_right hp (integral_nonneg (fun _ => sq_nonneg _))).trans hs
  exact Real.sqrt_nonneg _

/-- Use the constant function as the second factor in Cauchy–Schwarz.
This estimate also applies to vector valued functions. -/
theorem ray_mass (x : Icc a b) (f : Point n → F) (hf : Continuous f)
    (hk : n+1 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) :
    t^k * (∫ y : Icc a b, ‖f ((1-t^2) • x.val + t^2 • y.val)‖ ∂cellVolume a b) ≤
    size (cellVolume a b) 1 (fun _ => (1:ℝ)) *
      size (cellVolume a b) 1 (fun y : Icc a b => f y.val) := by
  let g := fun y : Icc a b => f ((1-t^2) • x.val + t^2 • y.val)
  have hg : Continuous g := hf.comp
    (continuous_const.add (continuous_const.smul continuous_subtype_val))
  have he := (Pairing.cauchy (m := cellVolume a b) (J := 1) continuous_const
    (fun _ => zero_le_one) (continuous_const (y := (1:ℝ))) hg.norm).2
  simp only [Pi.one_apply,one_mul,abs_norm] at he
  have heq : size (cellVolume a b) 1 (fun y => ‖g y‖) = size (cellVolume a b) 1 g := by
    simp only [size,norm_norm]
  rw [heq] at he
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg ht.1.le k)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ray_size x f hf hk ht) (Real.sqrt_nonneg _)

/-- Sum the mass estimate after changing variables for each derivative.
No factor depending on the number of terms is needed. -/
theorem ray_sum {ι : Type*} (B : Finset ι) (x : Icc a b)
    (f : ι → Point n → F) (hf : ∀ i, Continuous (f i))
    (hk : n+1 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) :
    t^k * (∫ y : Icc a b, ∑ i ∈ B, ‖f i ((1-t^2) • x.val + t^2 • y.val)‖ ∂cellVolume a b) ≤
      size (cellVolume a b) 1 (fun _ => (1:ℝ)) *
      ∑ i ∈ B, size (cellVolume a b) 1 (fun y : Icc a b => f i y.val) := by
  have hi (i : ι) : Integrable (fun y : Icc a b =>
      ‖f i ((1-t^2) • x.val + t^2 • y.val)‖) (cellVolume a b) :=
    Spatial.integrable_slice _ ((hf i).comp
      (continuous_const.add (continuous_const.smul continuous_subtype_val))).norm
  rw [integral_finset_sum B (fun i _ => hi i), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ray_mass x (f i) (hf i) hk ht

end
end Cusp.Cell
