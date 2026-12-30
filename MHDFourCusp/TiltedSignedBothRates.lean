import MHDFourCusp.TiltedSignedCorrected

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart Frame)

/-- At rarefying labels the clock diagonal has the favorable sign.
Unlike the compressive branch, this part requires no metric loss
in front of the sum of the two masses. -/
theorem clock_signed_pair_two_rates
    (η P T ζ b q₀ pz pb cross rem J compression : ℝ) (n : ℕ)
    (qpos : 0 < q₀) (hJ : 0 < J)
    (hZ : q₀ * ζ^2 ≤ pz) (hB : q₀ * b^2 ≤ pb)
    (hT : η * T ≤ q₀ / 2) (hx : |cross| ≤ η * b * (P * ζ + T * b))
    (hsmall : η^2 * P^2 / (2 * q₀^2) ≤ 1) :
    2 * (n : ℝ) * compression * (pz + rem + cross) ≤
      2 * (n : ℝ) * ((max 0 compression / J) *
        (1 + η^2 * P^2 / (2 * q₀^2)) + max 0 (-compression) / J) *
        (J * (pz + pb)) + 2 * (n : ℝ) * |compression| * |rem| := by
  by_cases hc : 0 ≤ compression
  · rw [max_eq_right hc, max_eq_left (neg_nonpos.mpr hc), zero_div, add_zero,
      abs_of_nonneg hc]
    convert clock_signed_pair_bound η P T ζ b q₀ pz pb cross rem J compression n
      qpos hJ hc hZ hB hT hx using 1 <;> ring
  · have hn := (lt_of_not_ge hc).le
    rw [max_eq_left hn, zero_div, zero_mul, zero_add,
      max_eq_right (neg_nonneg.mpr hn), abs_of_nonpos hn]
    have hpz : 0 ≤ pz := (mul_nonneg qpos.le (sq_nonneg ζ)).trans hZ
    have hxb := (neg_le_abs cross).trans
      (clock_pair_quadratic_loss η P T ζ b q₀ pz pb cross qpos hZ hB hT hx)
    have hk := mul_le_mul_of_nonneg_right hsmall hpz
    rw [one_mul] at hk
    have hbase : -(pz + rem + cross) ≤ pz + pb + |rem| := by
      linarith only [hpz,hxb,hk,neg_le_abs rem]
    have ht : 0 ≤ (2 * (n : ℝ)) * (-compression) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (neg_nonneg.mpr hn)
    have hmul := mul_le_mul_of_nonneg_left hbase ht
    have he : 2 * (n : ℝ) * (-compression / J) * (J * (pz + pb)) =
        2 * (n : ℝ) * (-compression) * (pz + pb) := by
      field_simp [hJ.ne']
      <;> ring
    rw [he, ← mul_add]
    convert hmul using 1 <;> ring

/-- The actual corrected MHD column, with positive and negative
compression separated before the fixed-cut estimates are inserted. -/
theorem actual_clock_signed_corrected_two_rates (q : Chart) (x : Point) (hv : q.Valid x)
    (a : Fin 2 → ℝ) (h : TimeData) (Remainder : State)
    (K compression : ℝ) (n : ℕ)
    (hK : 0 ≤ K)
    (hSpeed : ∀ i : Fin 2, |q.U x (v i.succ)| + ConeSpeed.speed (q.U x) ≤ 7/4)
    (hpos : 0 < 1-(7/4 : ℝ)*∑ i, |a i|)
    (hsmall : (∑ i, |a i|) * (7*K) ≤ (1-(7/4 : ℝ)*∑ i, |a i|)/2)
    (hgauges : let c := (symbols q.e).coeff (pack (q.data x))
      c.ℓ c.V = 0 ∧ (∀ i, c.ℓ (h.w i) = 0) ∧ ∀ i, c.M (c.Ri i) = c.C i c.R)
    (hP : let c := (symbols q.e).coeff (pack (q.data x))
      ∀ u, metricLength (q.U x) (c.P u) ≤ K * metricLength (q.U x) u) :
    let c := (symbols q.e).coeff (pack (q.data x))
    let A := metric (q.U x)
    let Z := c.Z h
    let B := Corrected.B c h
    let pz := clockMass q x a Z
    let pb := ∑ i, clockMass q x a (B i)
    let cross := ∑ i, A (B i) (Coupling.imageB c (explicitJTimeFine c (clockInput a h)) i)
    let q₀ := 1-(7/4 : ℝ)*∑ i, |a i|
    let η := ∑ i, |a i|
    η^2*K^2/(2*q₀^2) ≤ 1 →
    2 * (n : ℝ) * compression * (A Z (Z - clockD c a Z + Remainder) + cross) ≤
      2 * (n : ℝ) * ((max 0 compression / c.J) * (1 + η^2*K^2/(2*q₀^2)) +
        max 0 (-compression) / c.J) * (c.J * (pz+pb)) +
      2 * (n : ℝ) * |compression| * |A Z Remainder| := by
  dsimp only
  intro hmetric
  let c := (symbols q.e).coeff (pack (q.data x))
  let A := metric (q.U x)
  let Z := c.Z h
  let B := Corrected.B c h
  let N := metricLength (q.U x)
  let b := Real.sqrt (∑ i, A (B i) (B i))
  let pz := clockMass q x a Z
  let pb := ∑ i, clockMass q x a (B i)
  let cross := ∑ i, A (B i) (Coupling.imageB c (explicitJTimeFine c (clockInput a h)) i)
  let q₀ := 1-(7/4 : ℝ)*∑ i, |a i|
  let η := ∑ i, |a i|
  obtain ⟨hV, hw, hr⟩ : c.ℓ c.V = 0 ∧ (∀ i, c.ℓ (h.w i) = 0) ∧
      ∀ i, c.M (c.Ri i) = c.C i c.R := hgauges
  have hR : c.ℓ c.R = 1 := hv.base.normalized
  have hJ : 0 < c.J := hv.positive
  have hdiag (i : Fin 2) : 0 ≤ A (B i) (B i) := ConeSpeed.metric_nonneg hv.ambient _
  have hb (i : Fin 2) : N (B i) ≤ b :=
    Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => A (B j) (B j))
      (fun j _ => hdiag j) (Finset.mem_univ i))
  have hb2 : b^2 = ∑ i, A (B i) (B i) :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hdiag i)
  have hz : q₀ * (N Z)^2 ≤ pz := clockMass_lower q x hv a Z hSpeed
  have hbc : q₀ * b^2 ≤ pb := by
    rw [hb2,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have hi := clockMass_lower q x hv a (B i) hSpeed
      rwa [metricLength,Real.sq_sqrt (hdiag i)] at hi
  have hcross : |cross| ≤ η * b * (K * N Z + (7*K)*b) := by
    change |(∑ i, metric (q.U x) (B i)
      (Coupling.imageB c (explicitJTimeFine c (clockInput a h)) i))| ≤ _
    rw [clock_companion_pair_sum (q.U x) c a h B hV hw hr]
    unfold clockT
    simp only [← project_corrected c h hR hV hw]
    exact actual_clock_companion_loss q x hv a B Z c.P K b hK hb hP hSpeed
  have hm : A Z (Z - clockD c a Z + Remainder) = pz + A Z Remainder := by
    rw [map_add] <;> rfl
  change 2 * (n : ℝ) * compression * (A Z (Z - clockD c a Z + Remainder) + cross) ≤ _
  rw [hm]
  exact clock_signed_pair_two_rates η K (7*K) (N Z) b q₀ pz pb cross (A Z Remainder) c.J
    compression n hpos hJ hz hbc hsmall hcross hmetric

end MHDFourCusp.MHD.PressureWord.Recovery.Product
