import MHDFourCusp.TiltedCurlScaled

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

/-- Scalar end of the actual tested-curl estimate. z and y bound tested
norms, while b and d bound the two source groups after M-image reduction.
Use the same spacing and the same energy in both applications. -/
theorem tested_curl_weight_assembly
    {m J p z y b d S P L Γ g A : ℝ}
    (hm : 0 < m) (hmJ : m ≤ J) (hS : 0 ≤ S) (hP : 1 ≤ P)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hz₀ : 0 ≤ z) (hy₀ : 0 ≤ y) (hb₀ : 0 ≤ b) (hd₀ : 0 ≤ d)
    (hz : m ^ p * (Real.sqrt J * z) ≤ 5 * P^2 * S)
    (hy : m ^ p * (Real.sqrt J * y) ≤ 2 * P * S)
    (hb : m ^ (p+3/10) * b ≤ P^3 * (L * (Γ*S)))
    (hd : m ^ (p+3/10) * d ≤ P^2 * (L * (Γ*S))) :
    m ^ (2*p) * (2 * |g| * A * (z*b + y*d)) ≤
      14 * |g| * A * P^5 * L * Γ * m ^ (-(4/5 : ℝ)) * S^2 := by
  let r := m ^ (-(4/5 : ℝ))
  have hp : 0 ≤ P := zero_le_one.trans hP
  have hr : 0 ≤ r := (Real.rpow_pos_of_pos hm _).le
  have hpair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hc : 0 ≤ c) (hd : 0 ≤ d)
      (hza : m ^ p * (Real.sqrt J * a) ≤ c*S)
      (hzb : m ^ (p+3/10) * b ≤ d*S) :
      m ^ (2*p) * (a*b) ≤ (c*d) * (r*S^2) := by
    -- Scale the two bounds directly to avoid division by c, which may vanish.
    have hza' : m ^ p * (Real.sqrt m * a) ≤ c*S :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmJ) ha)
        (Real.rpow_pos_of_pos hm p).le).trans hza
    have hprod := mul_le_mul hza' hzb
      (mul_nonneg (Real.rpow_pos_of_pos hm _).le hb) (mul_nonneg hc hS)
    have he : m ^ (2*p+4/5) * (a*b) ≤ (c*d)*S^2 := by
      calc
        _ = (m ^ p * (Real.sqrt m * a)) * (m ^ (p+3/10) * b) := by
          rw [Real.sqrt_eq_rpow]
          rw [show 2*p+4/5 = (p+1/2)+(p+3/10) by ring,
            Real.rpow_add hm,Real.rpow_add hm]
          ring
        _ ≤ (c*S)*(d*S) := hprod
        _ = _ := by ring
    have hpow : r * m ^ (2*p+4/5) = m ^ (2*p) := by
      dsimp [r]
      rw [← Real.rpow_add hm]
      congr 1 <;> ring
    calc
      _ = r * (m ^ (2*p+4/5) * (a*b)) :=
        (congrArg (fun u : ℝ => u*(a*b)) hpow.symm).trans (mul_assoc _ _ _)
      _ ≤ r * ((c*d)*S^2) := mul_le_mul_of_nonneg_left he hr
      _ = _ := by ring
  have Hb := hpair hz₀ hb₀ (show 0 ≤ 5*P^2 by positivity)
    (show 0 ≤ P^3*L*Γ by positivity) hz
    (hb.trans_eq (by ring : P^3 * (L * (Γ*S)) = (P^3*L*Γ)*S))
  have Hd := hpair hy₀ hd₀ (show 0 ≤ 2*P by positivity)
    (show 0 ≤ P^2*L*Γ by positivity) hy
    (hd.trans_eq (by ring : P^2 * (L * (Γ*S)) = (P^2*L*Γ)*S))
  have hpp : P^3 ≤ P^5 :=
    calc
      P^3 = P^3 * 1 := by ring
      _ ≤ P^3 * P^2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (P-1)]) (by positivity)
      _ = P^5 := by ring
  have hd' : 2*P^3*(L*Γ*(r*S^2)) ≤ 2*P^5*(L*Γ*(r*S^2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpp (by norm_num)) (by positivity)
  have hweighted : m ^ (2*p) * (z*b + y*d) ≤ 7*P^5*(L*Γ*(r*S^2)) := by
    rw [mul_add]
    nlinarith only [Hb,Hd,hd']
  calc
    _ = (2 * |g| * A) * (m ^ (2*p) * (z*b+y*d)) := by ring
    _ ≤ (2 * |g| * A) * (7*P^5*(L*Γ*(r*S^2))) :=
      mul_le_mul_of_nonneg_left hweighted (by positivity)
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
