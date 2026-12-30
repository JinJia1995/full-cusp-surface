import MHDFourCusp.TiltedLowerCorrectedFlux

/-! Pair the remaining lower sources in the metric of the corrected
normal square. The genuinely non-spacing-weighted source stays separate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy
open Cusp

namespace Fields

theorem lower_inverse_metric_adj (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (L : Mat) (hR : ∀ v, f.lowerClockMatrix p a (L v) = v)
    (v w : State) :
    f.A p (L v) w = f.A p v (L w) := by
  calc
    _ = f.A p (L v) (f.lowerClockMatrix p a (L w)) := by rw [hR]
    _ = f.A p (f.lowerClockMatrix p a (L v)) (L w) :=
      (f.lowerClockMatrix_adj p a hu _ _).symm
    _ = _ := by rw [hR]

/-- The two occurrences of the actual spacing-weighted source are
collected before estimating; no commutation of the normal symbol
with the inverse clock is used. -/
theorem lower_source_metric_identity (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (L : Mat)
    (hR : ∀ v, f.lowerClockMatrix p a (L v) = v)
    (hL : ∀ v, L (f.lowerClockMatrix p a v) = v)
    (z q q₀ Y U : State) :
    let K := f.lowerClockMatrix p a
    let S := f.lowerSideMatrix p a
    let M := f.M p
    let ell := f.m p
    let J := f.J p
    let σ := f.σ p
    let V := M z
    let Aₗ := fun v w => f.A p v (L w)
    2 * f.A p V (f.test p q + ell • (J • Y - S (L (M q + J • q₀ - J • (σ • U + Y))))) +
      2 * J * f.A p (f.test p z) q₀ =
    2 * Aₗ V (K q - ell • M q) + 2 * J * Aₗ (K z - ell • V) q₀ +
      2 * ell * J * Aₗ V (Y + σ • S U) := by
  intro K S M ell J σ V Aₗ
  have hK (w : State) : K w = w - S w := rfl
  have hLK (w : State) : L (K w) = w := hL w
  have hS (w : State) : S w = w - K w := by rw [hK,sub_sub_cancel]
  have hSL (w : State) : S (L w) = L w - w := by rw [hS,hR]
  have hLS (w : State) : L (S w) = L w - w := by rw [hS,map_sub,hL]
  have ht (w : State) : f.test p w = w - ell • M w := by
    simp only [test, H_apply, ell, M, Fields.M]
  have hx :
      f.test p q + ell • (J • Y - S (L (M q + J • q₀ - J • (σ • U + Y)))) =
      L (K q - ell • M q) + ell • (J • L (Y + σ • S U)) - ell • (J • L (S q₀)) := by
    rw [ht, hSL]
    simp only [map_add, map_sub, map_smul, hLK, hLS, smul_add, smul_sub]
    abel
  have hA (v w : State) : f.A p v (L w) = f.A p (L v) w :=
    (f.lower_inverse_metric_adj p a hu L hR v w).symm
  rw [hx, ht]
  dsimp only [Aₗ]
  simp only [map_add, map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hLS]
  rw [hA (K z) q₀, hLK z, hA V q₀]
  dsimp only [V]
  ring

end Fields
end MHDFourCusp.MHD.PressureEnergy

namespace MHDFourCusp.MHD.PressureEnergy
open Cusp

/-- The sharp bilinear estimate from a diagonal bound, with the two
input amplitudes balanced before polarization. -/
private theorem lower_symmetric_form_bound
    (A B : Cusp.LocalEnergy.Form State)
    (hA : ∀ v, v ≠ 0 → 0 < A v v)
    (hB : ∀ v w, B v w = B w v)
    (C : ℝ)
    (hd : ∀ v, |B v v| ≤ C * A v v) (v w : State) :
    |B v w| ≤ C * (Real.sqrt (A v v) * Real.sqrt (A w w)) := by
  have hbal (v w : State) : 2 * |B v w| ≤ C * (A v v + A w w) := by
    have hp : B (v+w) (v+w) - B (v-w) (v-w) = 4 * B v w := by
      simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        hB w v]
      ring
    have hq : A (v+w) (v+w) + A (v-w) (v-w) = 2 * A v v + 2 * A w w := by
      simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
      ring
    have hh := (abs_sub (B (v+w) (v+w)) (B (v-w) (v-w))).trans
      (add_le_add (hd (v+w)) (hd (v-w)))
    rw [hp, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), ← mul_add, hq] at hh
    linarith only [hh]
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  let r := Real.sqrt (A v v)
  let s := Real.sqrt (A w w)
  have hr : 0 < r := Real.sqrt_pos.2 (hA v hv)
  have hs : 0 < s := Real.sqrt_pos.2 (hA w hw)
  have hr₂ : A v v = r ^ 2 := (Real.sq_sqrt (hA v hv).le).symm
  have hs₂ : A w w = s ^ 2 := (Real.sq_sqrt (hA w hw).le).symm
  have hh := hbal (s • v) (r • w)
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hr.le, abs_of_nonneg hs.le] at hh
  rw [hr₂, hs₂] at hh
  change |B v w| ≤ C * (r*s)
  exact (mul_le_mul_left (show 0 < 2*r*s by positivity)).mp
    (show 2*r*s * |B v w| ≤ 2*r*s * (C*(r*s)) by linarith only [hh])

namespace Fields

theorem lower_transverse_bilinear (f : Fields) (p : Point) (hu : f.U p ∈ Ω)
    (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4) (i : Fin 2) (v w : State) :
    |f.A p v (f.D i p w)| ≤ (7/4 : ℝ) *
      (Real.sqrt (f.A p v v) * Real.sqrt (f.A p w w)) := by
  let B := (f.A p).comp (f.D i p)
  have hB (v w : State) : B v w = B w v := by
    exact (symbol_adj i.succ hu v w).trans (metric_comm _ _ _)
  have hd (v : State) : |B v v| ≤ (7/4 : ℝ) * f.A p v v := by
    exact (ConeSpeed.symbol_bound i.succ hu v).trans
      (mul_le_mul_of_nonneg_right (hs i) (ConeSpeed.metric_nonneg hu v))
  have hb := lower_symmetric_form_bound (f.A p) B
    (fun v hv => metric_pos hu v hv) hB (7/4) hd v w
  have he : f.A p v (f.D i p w) = B v w := (symbol_adj i.succ hu v w).symm
  rwa [he]

theorem lower_spatial_source_sqrt (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) (L : Mat)
    (hR : ∀ v, f.lowerClockMatrix p a (L v) = v) (hJ : 0 ≤ f.J p)
    (V U : State) (X : Fin 2 → State) :
    let S := f.lowerSideMatrix p a
    let Y := ∑ i, f.D i p (X i)
    let J := f.J p
    let r := Real.sqrt (J * f.A p V (L V))
    let s := fun v => Real.sqrt (J * f.A p v v)
    |J * f.A p V (L (Y + f.σ p • S U))| ≤
      r * ((7/3 : ℝ) * (∑ i, s (X i)) + (7/12 : ℝ) * |f.σ p| * s U) := by
  intro S Y J r s
  have hA (w : State) : f.A p V (L w) = f.A p (L V) w :=
    (f.lower_inverse_metric_adj p a hu L hR V w).symm
  have hLv := f.lowerClockMatrix_coercive p a hu hs ha (L V)
  rw [hR] at hLv
  have hnorm : Real.sqrt (f.A p (L V) (L V)) ≤
      (4/3 : ℝ) * Real.sqrt (f.A p V (L V)) := by
    have h : f.A p (L V) (L V) ≤ (16/9 : ℝ) * f.A p V (L V) := by linarith only [hLv]
    apply (Real.sqrt_le_sqrt h).trans_eq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16/9)]
    have he : Real.sqrt (16/9 : ℝ) = (4/3 : ℝ) := by
      rw [← Real.sqrt_sq (show (0:ℝ) ≤ 4/3 by norm_num)]
      congr 1 <;> norm_num
    rw [he]
  let Q := fun v => Real.sqrt (f.A p v v)
  let R := Real.sqrt (f.A p V (L V))
  have hQ (v : State) : 0 ≤ Q v := Real.sqrt_nonneg _
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hi (i : Fin 2) (v : State) : |f.A p (L V) (f.D i p v)| ≤
      (7/3 : ℝ) * R * Q v := by
    have hh := mul_le_mul_of_nonneg_right hnorm (hQ v)
    have ht := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 7/4 by norm_num)
    exact (f.lower_transverse_bilinear p hu hs i (L V) v).trans (ht.trans_eq (by ring))
  have hY : |f.A p (L V) Y| ≤ (7/3 : ℝ) * R * (∑ i, Q (X i)) := by
    unfold Y
    rw [map_sum, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i (X i))
  have hS : |f.A p (L V) (S U)| ≤ (7/12 : ℝ) * R * Q U := by
    unfold S Fields.lowerSideMatrix
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum,
      map_smul, smul_eq_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [abs_mul]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (hi i U) (abs_nonneg (a i)))
    rw [← Finset.sum_mul] at hsum
    calc
      _ ≤ (∑ i, |a i|) * ((7/3 : ℝ) * R * Q U) := hsum
      _ ≤ (1/4 : ℝ) * ((7/3 : ℝ) * R * Q U) :=
        mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by ring
  have hb : |f.A p V (L (Y + f.σ p • S U))| ≤
      R * ((7/3 : ℝ) * (∑ i, Q (X i)) + (7/12 : ℝ) * |f.σ p| * Q U) := by
    rw [hA, map_add, map_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add hY (mul_le_mul_of_nonneg_left hS (abs_nonneg _))).trans_eq (by ring)
  have hr : r = Real.sqrt J * R := Real.sqrt_mul hJ _
  have hq (v : State) : s v = Real.sqrt J * Q v := Real.sqrt_mul hJ _
  rw [abs_mul, abs_of_nonneg hJ, hr]
  simp_rw [hq]
  rw [← Finset.mul_sum]
  have hJ' : Real.sqrt J ^ 2 = J := Real.sq_sqrt hJ
  apply (mul_le_mul_of_nonneg_left hb hJ).trans_eq
  change J * _ = _
  conv_lhs => rw [← hJ']
  ring

end Fields
end MHDFourCusp.MHD.PressureEnergy

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureEnergy
open PressureRows (D Axis dy db)
open Divergence (dt)

/-- Exact collection of the lower Z work after the longitudinal
principal term was moved to the flux. The same actual curl-corrected
rows and all Y work remain in the identity. -/
theorem lower_actual_source_in_corrected_metric (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hg0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (h : G.Smooth W (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let Z := G.Z W
    let V := f.M p (Z p)
    let c := G.c p
    let e := lowerCurlRows c (Graph.diff W p)
    let q := c.Q e (W p) (G.change p)
    let q₀ := c.Q₀ e (W p) (G.change p)
    let a := lowerClockSlope t g x
    let K := f.lowerClockMatrix p a
    let S := f.lowerSideMatrix p a
    let L := Ring.inverse K
    let Aₗ := fun v w => f.A p v (L w)
    let N := K - f.m p • f.M p
    let Y := ∑ i : Axis, f.D i p (D (dy i) (Z ∘ F) x)
    let U := D db (Z ∘ F) x
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (G.q p).M (G.q p).R = 0 →
    (∀ i, (G.q p).M ((G.q p).RK i) = (G.q p).C i (G.q p).R) →
    lowerRemaining G W p - 2 * f.m p * lowerCorrectionForm G t d₀ g x V (f.M p U) =
      2 * Aₗ V (N q) + 2 * f.J p * Aₗ (N (Z p)) q₀ +
      2 * f.m p * f.J p * Aₗ V (Y + f.σ p • S U) +
      Cusp.TransportFlux.paired c (W p) (f.A p) (lowerActualYForce G W p) +
      G.errorY W p + G.lowerRegularCoefficient W p := by
  intro F p f Z V c e q q₀ a K S L Aₗ N Y U hu hs ha hR hRi
  have hsrc := lower_actual_remaining_longitudinal_split G W t d₀ g x ht hb hy hg hg0 hgb hn h
    hu hs ha hR hRi
  have he := f.lower_source_metric_identity p a hu L
    (fun v => (f.lowerClockMatrix_ringInverse p a hu hs ha v).2)
    (fun v => (f.lowerClockMatrix_ringInverse p a hu hs ha v).1) (Z p) q q₀ Y U
  have hS (v : State) : (∑ i, a i • f.D i p (L v)) = S (L v) := by
    simp only [S, Fields.lowerSideMatrix, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply]
  dsimp only at hsrc he
  rw [hS] at hsrc
  simp only [N, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
  linear_combination hsrc + he

end MHDFourCusp.MHD.PressureWord.Top


namespace MHDFourCusp.MHD.PressureWord.Top


theorem lower_actual_spatial_weight_step {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1)
    (α : Word) (j : Index) (hj : j ≠ none) :
    m ^ Recovery.Product.power α ≤ m ^ (-(9:ℝ)/10) * m ^ Recovery.Product.power (j :: α) := by
  rw [← Real.rpow_add hm]
  apply Real.rpow_le_rpow_of_exponent_ge hm hm₁
  have he : Recovery.Product.power (j :: α) ≤ Recovery.Product.power α + 9/10 := by
    rw [Recovery.Product.power_eq, Recovery.Product.power_eq, Recovery.Product.cons_degree, if_neg hj]
    exact max_le (by positivity) (by linarith only [le_max_right (0:ℝ) (Recovery.Product.degree α - 96/5)])
  linarith only [he]

/-- Pay both derivatives with their own square weight before using
the scalar two-square inequality. The exponent loss is not doubled. -/
theorem lower_actual_spatial_weight_pair {m r s : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1)
    (α : Word) (j : Index) (hj : j ≠ none) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (m ^ Recovery.Product.power α)^2 * (r*s) ≤
      m ^ (-(9:ℝ)/10) * (((m ^ Recovery.Product.power α * r)^2 + (m ^ Recovery.Product.power (j::α) * s)^2) / 2) := by
  let a := m ^ Recovery.Product.power α
  let b := m ^ Recovery.Product.power (j :: α)
  let k := m ^ (-(9:ℝ)/10)
  have ha : 0 ≤ a := (Real.rpow_pos_of_pos hm _).le
  have hk : 0 ≤ k := (Real.rpow_pos_of_pos hm _).le
  have h := lower_actual_spatial_weight_step hm hm₁ α j hj
  have hp := mul_le_mul_of_nonneg_right h (show 0 ≤ (a*r)*s from mul_nonneg (mul_nonneg ha hr) hs)
  have hy : (a*r)*(b*s) ≤ ((a*r)^2+(b*s)^2)/2 := by nlinarith only [sq_nonneg (a*r-b*s)]
  change a^2 * (r*s) ≤ k * (((a*r)^2+(b*s)^2)/2)
  have h₁ : a^2 * (r*s) ≤ k*((a*r)*(b*s)) := by linear_combination hp
  exact h₁.trans (mul_le_mul_of_nonneg_left hy hk)

end MHDFourCusp.MHD.PressureWord.Top


namespace MHDFourCusp.MHD.PressureEnergy
open Cusp

namespace Fields

/-- The tilted Z mass is the physical form of K - ell M. Its bound
relative to K gives the dual estimate without taking an inverse of J. -/
theorem lower_time_form_order (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hm : |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (z : State) :
    let K := f.lowerClockMatrix p a
    let N := K - f.m p • f.M p
    (1/16 : ℝ) * f.A p z z ≤ f.A p (N z) z ∧
      f.A p (N z) z ≤ (17/9 : ℝ) * f.A p (K z) z := by
  intro K N
  have hz : 0 ≤ f.A p z z := ConeSpeed.metric_nonneg hu z
  have hK := f.lowerClockMatrix_coercive p a hu hs ha z
  have hM : |f.m p * f.A p (f.M p z) z| ≤ (1/2 : ℝ) * f.A p z z := by
    rw [abs_mul]
    calc
      _ ≤ |f.m p| * (bound (f.U p) (f.K p) (f.Λ p) * f.A p z z) :=
        mul_le_mul_of_nonneg_left (normal_bound hu (f.K p) (f.Λ p) z) (abs_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm hz
  have hM' := abs_le.mp hM
  simp only [N, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    map_sub, map_smul, smul_eq_mul]
  exact ⟨by linarith only [hK,hM'.2], by linarith only [hK,hM'.1]⟩

theorem lower_time_form_dual_bound (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hm : |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (L : Mat) (hR : ∀ v, f.lowerClockMatrix p a (L v) = v) (z : State) :
    let K := f.lowerClockMatrix p a
    let N := K - f.m p • f.M p
    f.A p (N z) (L (N z)) ≤ (17/9 : ℝ) * f.A p (N z) z := by
  intro K N
  let w := L (N z)
  let F := (f.A p).comp N
  have hF (v w : State) : F v w = F w v := by
    change f.A p (N v) w = f.A p (N w) v
    simp only [N, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      map_sub, map_smul, smul_eq_mul]
    have hk : f.A p (K v) w = f.A p (K w) v :=
      (f.lowerClockMatrix_adj p a hu v w).trans (metric_comm _ _ _)
    have hn : f.A p (f.M p v) w = f.A p (f.M p w) v :=
      (normal_adj hu v w).trans (metric_comm _ _ _)
    rw [hk,hn]
  have hpos (v : State) (hv : v ≠ 0) : 0 < F v v :=
    (mul_pos (by norm_num : (0:ℝ) < 1/16) (metric_pos hu v hv)).trans_le
      (f.lower_time_form_order p a hu hs ha hm v).1
  have hnonneg (v : State) : 0 ≤ F v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hpos v hv).le
  have hcs : |F z w| ≤ Real.sqrt (F z z) * Real.sqrt (F w w) := by
    refine (lower_symmetric_form_bound F F hpos hF 1 ?_ z w).trans_eq (one_mul _)
    intro v
    rw [one_mul, abs_of_nonneg (hnonneg v)]
  have hcs₂ := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (hnonneg z), Real.sq_sqrt (hnonneg w)] at hcs₂
  have hw : K w = N z := hR (N z)
  have hFw : F w w ≤ (17/9 : ℝ) * F z w := by
    have hh := (f.lower_time_form_order p a hu hs ha hm w).2
    change F w w ≤ (17/9 : ℝ) * f.A p (K w) w at hh
    rwa [hw] at hh
  have hp : 0 ≤ F z w := by
    change 0 ≤ f.A p (N z) w
    rw [← hw]
    exact (mul_nonneg (by norm_num) (ConeSpeed.metric_nonneg hu w)).trans
      (f.lowerClockMatrix_coercive p a hu hs ha w)
  change F z w ≤ (17/9 : ℝ) * F z z
  by_cases h0 : F z w = 0
  · rw [h0]; exact mul_nonneg (by norm_num) (hnonneg z)
  have hmul := hcs₂.trans (mul_le_mul_of_nonneg_left hFw (hnonneg z))
  exact (mul_le_mul_left (lt_of_le_of_ne hp (Ne.symm h0))).mp
    (show F z w * F z w ≤ F z w * ((17/9 : ℝ) * F z z) by linarith only [hmul])

theorem lower_q₀_spacing_product (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hm : |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (L : Mat) (hR : ∀ v, f.lowerClockMatrix p a (L v) = v)
    (hJ : 0 ≤ f.J p) (z q₀ : State) :
    let K := f.lowerClockMatrix p a
    let N := K - f.m p • f.M p
    let J := f.J p
    |J * f.A p (N z) (L q₀)| ≤ Real.sqrt ((17/9 : ℝ) * (J * f.A p (N z) z)) *
      Real.sqrt (J * f.A p q₀ (L q₀)) := by
  intro K N J
  let Aₗ := (f.A p).comp L
  have haₗ (v w : State) : Aₗ v w = f.A p v (L w) :=
    f.lower_inverse_metric_adj p a hu L hR v w
  have hpos (v : State) (hv : v ≠ 0) : 0 < Aₗ v v := by
    rw [haₗ]
    exact (mul_pos (by norm_num : (0:ℝ) < 16/23) (metric_pos hu v hv)).trans_le
      (f.lowerClockInverse_damping p a hu hs ha L hR v)
  have hSym (v w : State) : Aₗ v w = Aₗ w v := (haₗ v w).trans (metric_comm _ _ _)
  have hnonneg (v : State) : 0 ≤ Aₗ v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hpos v hv).le
  have hcs : |Aₗ (N z) q₀| ≤ Real.sqrt (Aₗ (N z) (N z)) * Real.sqrt (Aₗ q₀ q₀) := by
    refine (lower_symmetric_form_bound Aₗ Aₗ hpos hSym 1 ?_ (N z) q₀).trans_eq
      (one_mul _)
    intro v
    rw [one_mul, abs_of_nonneg (hnonneg v)]
  simp_rw [haₗ] at hcs
  have hb := Real.sqrt_le_sqrt (f.lower_time_form_dual_bound p a hu hs ha hm L hR z)
  rw [abs_mul,abs_of_nonneg hJ]
  refine (mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))) hJ).trans_eq ?_
  rw [show (17/9 : ℝ) * (J * f.A p (N z) z) =
    J * ((17/9 : ℝ) * f.A p (N z) z) by ring, Real.sqrt_mul hJ, Real.sqrt_mul hJ]
  conv_lhs => rw [← Real.sq_sqrt hJ]
  ring

end Fields
end MHDFourCusp.MHD.PressureEnergy

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureEnergy
open PressureRows (D Axis dy db)

/-- The Z component used in the dual source estimate is part of the
already existing lower time density on the very same column. -/
theorem lower_time_form_on_existing_mass (G : Graph) (W : Point → Col)
    (p : Point) (a : Fin 2 → ℝ) :
    let f := G.fields
    let Z := G.Z W p
    let N := f.lowerClockMatrix p a - f.m p • f.M p
    lowerTiltedMass G W p a =
      f.A p (N Z) Z + (1 + ∑ i, a i * G.d i p) * G.squareY W p := by
  intro f Z N
  have hD : f.A p (f.lowerSideMatrix p a Z) Z =
      ∑ i, a i * f.AD i p Z Z := by
    simp only [Fields.lowerSideMatrix, Fields.AD, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul,
      smul_eq_mul]
  have hY :
      (∑ i, a i * (f.AD i p Z Z - G.d i p * G.squareY W p)) =
      (∑ i, a i * f.AD i p Z Z) - (∑ i, a i * G.d i p) * G.squareY W p := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change f.mass p Z Z + G.squareY W p -
      (∑ i, a i * (f.AD i p Z Z - G.d i p * G.squareY W p)) = _
  rw [hY]
  simp only [N, Fields.lowerClockMatrix, Fields.mass, Fields.B,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul,
    smul_eq_mul, hD]
  ring

/-- Pure spatial terms on an actual affine lower cut, with the
physical (J) shared between the two factors. -/
theorem lower_actual_spatial_source_product (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let Z := G.Z W
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let J := f.J p
    let V := f.M p (Z p)
    let X := fun i : Axis => D (dy i) (Z ∘ F) x
    let U := D db (Z ∘ F) x
    let Y := ∑ i, f.D i p (X i)
    let S := f.lowerSideMatrix p a
    let r := Real.sqrt (J * f.A p V (L V))
    let s := fun v => Real.sqrt (J * f.A p v v)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    0 ≤ J →
    |g x * (2 * f.m p * J * f.A p V (L (Y + f.σ p • S U)))| ≤
      2 * |g x * f.m p| * r *
        ((7/3 : ℝ) * (∑ i, s (X i)) + (7/12 : ℝ) * |f.σ p| * s U) := by
  intro F p f Z a L J V X U Y S r s hu hs ha hJ
  have h := f.lower_spatial_source_sqrt p a hu hs ha L
    (fun v => (f.lowerClockMatrix_ringInverse p a hu hs ha v).2) hJ V U X
  change |J * f.A p V (L (Y + f.σ p • S U))| ≤
      r * ((7/3 : ℝ) * (∑ i, s (X i)) + (7/12 : ℝ) * |f.σ p| * s U) at h
  rw [show g x * (2 * f.m p * J * f.A p V (L (Y + f.σ p • S U))) =
    (2 * (g x * f.m p)) * (J * f.A p V (L (Y + f.σ p • S U))) by ring,
    abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (abs_nonneg _))).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy (Graph)
open PressureRows (Chart D HasD clockChange)
open Divergence (dt)
open scoped ContDiff

private def lowerPackedTail : Q →L[ℝ] Cusp.Normal.State (Fin 2) State :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
private def lowerPackedV : Q →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ _ _).comp lowerPackedTail
private def lowerPackedW (i : Fin 2) : Q →L[ℝ] State :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp lowerPackedTail)
private def lowerPackedK (i : Fin 2) : Q →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

def lowerPackedZMap (G : Graph) (p : Point) : Q →L[ℝ] State :=
  (G.fields.M p).comp lowerPackedV +
    ∑ i, (G.C i p).comp (lowerPackedW i - (lowerPackedK i).smulRight (G.V p))

theorem lowerPackedZMap_apply (G : Graph) (p : Point) (w : Q) :
    lowerPackedZMap G p w = (G.c p).Z (StripNorm.column w) := by
  simp only [lowerPackedZMap, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply]
  rfl

theorem lowerPackedZMap_smooth {G : Graph} {p : Point} (hG : G.FrameC1 p) :
    ContDiffAt ℝ 1 (lowerPackedZMap G) p := by
  unfold lowerPackedZMap
  exact (hG.M.clm_comp contDiffAt_const).add <|
    ContDiffAt.sum fun i _ => (hG.C i).clm_comp (contDiffAt_const.sub (contDiffAt_const.smulRight hG.V))

/-- Differentiating the same pulled Z column gives exactly the next
spatial word, plus the derivative of the physical coefficient map.
The geometry slots of the old word remain in that coefficient term. -/
theorem entrance_lower_Z_neighbor (q : Chart) (G : Graph) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word) (i : Index)
    (ht : t dt = 1)
    (hg : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hF : DifferentiableAt ℝ (affineClock t d₀ g) x)
    (hG : G.FrameC1 (affineClock t d₀ g x))
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x) :
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let T := jet α (state q ∘ F)
    D (Cusp.Cartesian.e i) (G.Z W ∘ F) x =
      G.Z (entranceWordColumn q t d₀ g (i::α)) p +
      D (Cusp.Cartesian.e i) (lowerPackedZMap G ∘ F) x (T x) := by
  intro F p W T
  let j := Cusp.Cartesian.e i
  have hT : DifferentiableAt ℝ T x := (jet_smooth hf α).differentiableAt (by simp)
  have hC : DifferentiableAt ℝ (lowerPackedZMap G ∘ F) x :=
    ((lowerPackedZMap_smooth hG).differentiableAt le_rfl).comp x hF
  have hh := (HasD.eval hC j).apply (HasD.eval hT j)
  have heq : (fun y => (lowerPackedZMap G (F y)) (T y)) =ᶠ[𝓝 x] G.Z W ∘ F := by
    filter_upwards [entranceWordColumn_germ q t d₀ g α x ht hg] with y hy
    exact (lowerPackedZMap_apply G (F y) (T y)).trans (congrArg ((G.c (F y)).Z) hy.symm)
  have hd := (hh.congr heq).value
  change D j (G.Z W ∘ F) x = (D j (lowerPackedZMap G ∘ F) x) (T x) +
    (lowerPackedZMap G p) (step i T x) at hd
  rw [← commute hf α i, ← jet_cons] at hd
  rw [hd, add_comm, lowerPackedZMap_apply]
  exact congrArg (fun w => (G.c p).Z w + D j (lowerPackedZMap G ∘ F) x (T x))
    (entranceWordColumn_at q t d₀ g (i :: α) x ht hg).symm

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureEnergy
open PressureRows (Axis)

/-- The actual spacing-weighted q₀ term is bounded using the already
present time mass, on the same cut and the same entrance column. -/
theorem lower_actual_q₀_from_time_mass (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N := f.lowerClockMatrix p a - f.m p • f.M p
    let c := G.c p
    let e := lowerCurlRows c (Graph.diff W p)
    let q₀ := c.Q₀ e (W p) (G.change p)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    0 ≤ f.J p →
    |f.J p * f.A p (N (G.Z W p)) (L q₀)| ≤
      Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x) *
        Real.sqrt (f.J p * f.A p q₀ (L q₀)) := by
  intro p f a L N c e q₀ hu hs ha hd hm hJ
  have hbase := f.lower_q₀_spacing_product p a hu hs ha hm L
    (fun v => (f.lowerClockMatrix_ringInverse p a hu hs ha v).2) hJ (G.Z W p) q₀
  have hY : 0 ≤ G.squareY W p := by
    unfold Graph.squareY
    exact Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hu _
  have hi (i : Axis) : -(7/4 : ℝ) * |a i| ≤ a i * G.d i p := by
    have h' : |a i * G.d i p| ≤ (7/4 : ℝ) * |a i| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hd i) (abs_nonneg (a i))).trans_eq (mul_comm _ _)
    have h₀ := (abs_le.mp h').1
    linarith only [h₀]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum] at hsum
  have hYcoef : 0 ≤ 1 + ∑ i, a i * G.d i p := by linarith only [hsum,ha]
  have htime : f.A p (N (G.Z W p)) (G.Z W p) ≤ lowerTiltedMass G W p a := by
    rw [lower_time_form_on_existing_mass]
    exact le_add_of_nonneg_right (mul_nonneg hYcoef hY)
  have hc : affineLowerCurrent G W t d₀ g .t x = f.J p * lowerTiltedMass G W p a :=
    affineLowerCurrent_time G W t d₀ g x
  rw [hc]
  apply hbase.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htime hJ) (by norm_num)

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureEnergy
open Cusp

theorem Fields.lower_sqrt_metric_add (f : Fields) (p : Point) (hu : f.U p ∈ Ω)
    (hJ : 0 ≤ f.J p) (v w : State) :
    Real.sqrt (f.J p * f.A p (v+w) (v+w)) ≤
      Real.sqrt (f.J p * f.A p v v) + Real.sqrt (f.J p * f.A p w w) := by
  let A := f.A p
  have hpos (z : State) (hz : z ≠ 0) : 0 < A z z := metric_pos hu z hz
  have hsym (z y : State) : A z y = A y z := metric_comm _ _ _
  have hn (z : State) : 0 ≤ A z z := ConeSpeed.metric_nonneg hu z
  have hd (z : State) : |A z z| ≤ (1:ℝ) * A z z := by rw [one_mul, abs_of_nonneg (hn z)]
  have hc : A v w ≤ Real.sqrt (A v v) * Real.sqrt (A w w) :=
    (le_abs_self _).trans ((lower_symmetric_form_bound A A hpos hsym 1 hd v w).trans_eq
      (one_mul _))
  have htri : Real.sqrt (A (v+w) (v+w)) ≤ Real.sqrt (A v v) + Real.sqrt (A w w) := by
    apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
    simp only [map_add, ContinuousLinearMap.add_apply, hsym w v]
    nlinarith only [hc, Real.sq_sqrt (hn v), Real.sq_sqrt (hn w)]
  simp only [Real.sqrt_mul hJ]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)

end MHDFourCusp.MHD.PressureEnergy

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy (Graph)
open PressureRows (Chart D clockChange)
open Divergence (dt)
open scoped ContDiff

/-- On a physical cut the derivative term spends a single spatial
weight step. The explicit coefficient derivative keeps the old word
and so does not incur the neighboring-word loss. -/
theorem entrance_lower_Z_weighted_neighbor (q : Chart) (G : Graph)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word) (i : Index)
    (ht : t dt = 1)
    (hg : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hF : DifferentiableAt ℝ (affineClock t d₀ g) x)
    (hG : G.FrameC1 (affineClock t d₀ g x))
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hJ : 0 ≤ G.fields.J (affineClock t d₀ g x))
    {m r : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1) (hi : i ≠ none) (hr : 0 ≤ r) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let W := entranceWordColumn q t d₀ g α
    let u := D (Cusp.Cartesian.e i) (G.Z W ∘ F) x
    let v := G.Z (entranceWordColumn q t d₀ g (i::α)) p
    let w := (D (Cusp.Cartesian.e i) (lowerPackedZMap G ∘ F) x)
      (jet α (state q ∘ F) x)
    let s := fun z => Real.sqrt (f.J p * f.A p z z)
    let a := m ^ Recovery.Product.power α
    let b := m ^ Recovery.Product.power (i::α)
    a^2 * (r*s u) ≤
      m ^ (-(9:ℝ)/10) * (((a*r)^2 + (b*s v)^2) / 2) + a^2 * (r*s w) := by
  intro F p f W u v w s a b
  have hu : u = v+w := entrance_lower_Z_neighbor q G t d₀ g x α i ht hg hF hG hf
  have htri : s u ≤ s v + s w := by
    rw [hu]
    exact f.lower_sqrt_metric_add p hG.state hJ v w
  have hs (z : State) : 0 ≤ s z := Real.sqrt_nonneg _
  have hstep : a^2 * (r*s v) ≤ m ^ (-(9:ℝ)/10) * (((a*r)^2+(b*s v)^2)/2) :=
    lower_actual_spatial_weight_pair hm hm₁ α i hi hr (hs v)
  calc
    _ ≤ a^2 * (r*(s v+s w)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hr) (sq_nonneg a)
    _ = a^2 * (r*s v) + a^2 * (r*s w) := by ring
    _ ≤ _ := add_le_add_right hstep _

end MHDFourCusp.MHD.PressureWord.Top
