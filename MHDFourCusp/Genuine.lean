import MHDFourCusp.Branches

/-!
# Genuine nonlinearity in both directions

Section 1, equation `eq:genuine`. We differentiate the dispersion relation
on the open set of oblique states. We keep the direction of differentiation
independent of the family until the last step, so that the formula also
gives the interaction coefficients for two different families.
-/

set_option autoImplicit false

namespace MHDFourCusp.MHD

open Filter Topology
open scoped ContDiff
noncomputable section

def genuine (i : Family) (u : State) : ℝ := fderiv ℝ (eigenvalue i) u (column i u)

/-- The direction is fixed at the base state. -/
def variation (j : Family) (u : State) (t : ℝ) := u + t • column j u

@[simp] theorem variation_zero (j : Family) (u : State) : variation j u 0 = u := by
  simp [variation]

theorem variation_deriv (j : Family) (u : State) :
    HasDerivAt (variation j u) (column j u) 0 := by
  simpa only [one_smul, id_eq, variation] using
    (((hasDerivAt_id (0 : ℝ)).smul_const (column j u)).const_add u)

theorem variation_coord (j : Family) (u : State) (k : Slot) :
    HasDerivAt (fun t => variation j u t k) (column j u k) 0 :=
  (coord k).hasFDerivAt.comp_hasDerivAt 0 (variation_deriv j u)

theorem variation_fderiv (j : Family) {u : State} {f : State → ℝ}
    (hf : DifferentiableAt ℝ f u) :
    HasDerivAt (fun t => f (variation j u t)) (fderiv ℝ f u (column j u)) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f u) (variation j u 0) := by
    rw [variation_zero]
    exact hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 (variation_deriv j u)

theorem variation_oblique (j : Family) {u : State} (hu : u ∈ oblique) :
    ∀ᶠ t in 𝓝 (0 : ℝ), variation j u t ∈ oblique :=
  (variation_deriv j u).continuousAt (oblique_open.mem_nhds (by simpa using hu))

theorem rho_deriv_column (j : Family) {u : State} (hu : u ∈ Ω) :
    HasDerivAt (fun t => rho (variation j u t)) (rho u) 0 := by
  have hx : u p * Real.exp (-u S) ≠ 0 :=
    (mul_pos (show 0 < u p from hu) (Real.exp_pos _)).ne'
  have h := (variation_coord j u p).mul (variation_coord j u S).neg.exp
  refine (h.rpow_const (p := (3 / 5 : ℝ)) (Or.inl (by simpa using hx))).congr_deriv ?_
  simp only [variation_zero, column_p, column_S, neg_zero, mul_zero, add_zero]
  rw [Real.rpow_sub_one hx]
  unfold rho gamma
  field_simp
  ring

theorem sound_deriv_column (j : Family) {u : State} (hu : u ∈ Ω) :
    HasDerivAt (fun t => sound (variation j u t)) ((gamma - 1) * sound u) 0 := by
  have hr := (rho_pos hu).ne'
  refine (((variation_coord j u p).const_mul gamma).div (rho_deriv_column j hu)
    (by simpa using hr)).congr_deriv ?_
  simp only [column_p, variation_zero, sound]
  field_simp
  ring

theorem alfven_deriv_column (j : Family) {u : State} (hu : u ∈ Ω) :
    HasDerivAt (fun t => alfven (variation j u t)) (-alfven u) 0 := by
  have hr := (rho_pos hu).ne'
  refine (((variation_coord j u (mag 0)).pow 2).div (rho_deriv_column j hu)
    (by simpa using hr)).congr_deriv ?_
  simp only [column_mag0, variation_zero, alfven, mul_zero, zero_mul, zero_sub]
  field_simp
  ring

theorem tang_deriv_column (j : Family) {u : State} (hu : u ∈ oblique) :
    HasDerivAt (fun t => tang (variation j u t))
      ((sqSpeed j u + alfven u) * tang u / (sqSpeed j u - alfven u)) 0 := by
  have hr := (rho_pos hu.1).ne'
  have hg := speed_gap j hu
  have h := ((variation_coord j u (mag 1)).pow 2).add ((variation_coord j u (mag 2)).pow 2)
  refine (h.div (rho_deriv_column j hu.1) (by simpa using hr)).congr_deriv ?_
  simp only [variation_zero, column_mag j u (show (1 : Fin 3) ≠ 0 by decide),
    column_mag j u (show (2 : Fin 3) ≠ 0 by decide), tang]
  norm_num
  field_simp
  ring

/-- The derivative of the dispersion polynomial at the chosen root. -/
theorem dispersion_slope (i : Family) (u : State) :
    2 * sqSpeed i u - (sound u + alfven u + tang u) = i.branch * Real.sqrt (disc u) := by
  unfold sqSpeed
  ring

theorem dispersion_slope_ne (i : Family) {u : State} (hu : u ∈ oblique) :
    2 * sqSpeed i u - (sound u + alfven u + tang u) ≠ 0 := by
  rw [dispersion_slope]
  refine mul_ne_zero ?_ (Real.sqrt_pos.mpr (disc_pos hu)).ne'
  rcases i.branch_cases with h | h <;> norm_num [h]

/-- Differentiate the two sides of the dispersion relation along the same line. -/
theorem sqSpeed_deriv_column (i j : Family) {u : State} (hu : u ∈ oblique) :
    (2 * sqSpeed i u - (sound u + alfven u + tang u)) *
        fderiv ℝ (sqSpeed i) u (column j u) =
      (gamma - 1) * sound u * (sqSpeed i u - alfven u)
        - alfven u * (sqSpeed i u - sound u)
        + sqSpeed i u * ((sqSpeed j u + alfven u) * tang u / (sqSpeed j u - alfven u)) := by
  have hz := variation_fderiv j ((sqSpeed_smooth i hu).differentiableAt (by simp))
  have ha := sound_deriv_column j hu.1
  have hd := alfven_deriv_column j hu.1
  have he := tang_deriv_column j hu
  have heq := ((hz.sub ha).mul (hz.sub hd)).unique
    ((hz.mul he).congr_of_eventuallyEq (by
      filter_upwards [variation_oblique j hu] with t ht using sqSpeed_eq i ht))
  simp only [variation_zero] at heq
  linarith only [heq]

/-- Differentiating the unsigned square also covers the left-moving branches. -/
theorem relSpeed_deriv_column (i j : Family) {u : State} (hu : u ∈ oblique) :
    2 * relSpeed i u * fderiv ℝ (relSpeed i) u (column j u) =
      fderiv ℝ (sqSpeed i) u (column j u) := by
  have hz := variation_fderiv j ((sqSpeed_smooth i hu).differentiableAt (by simp))
  have hr := variation_fderiv j ((relSpeed_smooth i hu).differentiableAt (by simp))
  have heq := (hr.pow 2).unique (hz.congr_of_eventuallyEq (by
    filter_upwards [variation_oblique j hu] with t ht using relSpeed_sq i ht))
  simpa using heq

theorem eigenvalue_deriv_column (i j : Family) {u : State} (hu : u ∈ oblique) :
    fderiv ℝ (eigenvalue i) u (column j u) =
      relSpeed j u + fderiv ℝ (sqSpeed i) u (column j u) / (2 * relSpeed i u) := by
  have h := variation_fderiv j ((eigenvalue_smooth i hu).differentiableAt (by simp))
  have hr := variation_fderiv j ((relSpeed_smooth i hu).differentiableAt (by simp))
  have heq := h.unique ((variation_coord j u (v 0)).add hr)
  rw [heq, column_v0]
  congr 1
  apply (eq_div_iff (mul_ne_zero two_ne_zero (relSpeed_ne i hu))).mpr
  rw [mul_comm, relSpeed_deriv_column i j hu]

/-- The cross coefficient for any pair of magnetosonic families. -/
theorem eigenvalue_cross (i j : Family) {u : State} (hu : u ∈ oblique) :
    fderiv ℝ (eigenvalue i) u (column j u) = relSpeed j u +
      ((gamma - 1) * sound u * (sqSpeed i u - alfven u)
        - alfven u * (sqSpeed i u - sound u)
        + sqSpeed i u * ((sqSpeed j u + alfven u) * tang u / (sqSpeed j u - alfven u))) /
      ((2 * sqSpeed i u - (sound u + alfven u + tang u)) * (2 * relSpeed i u)) := by
  rw [eigenvalue_deriv_column i j hu, ← sqSpeed_deriv_column i j hu,
    mul_div_mul_left _ _ (dispersion_slope_ne i hu)]

/-- The dispersion relation eliminates the transverse magnetic term when
the derivative is taken in the corresponding eigenvector direction. -/
theorem sqSpeed_deriv_self (i : Family) {u : State} (hu : u ∈ oblique) :
    (2 * sqSpeed i u - (sound u + alfven u + tang u)) *
      fderiv ℝ (sqSpeed i) u (column i u) =
    (gamma - 1) * sound u * (sqSpeed i u - alfven u) + sqSpeed i u * (sqSpeed i u - sound u) := by
  rw [sqSpeed_deriv_column i i hu]
  have he : sqSpeed i u * ((sqSpeed i u + alfven u) * tang u / (sqSpeed i u - alfven u)) =
      (sqSpeed i u + alfven u) * (sqSpeed i u - sound u) := by
    rw [← mul_div_assoc, mul_left_comm, ← sqSpeed_eq i hu, ← mul_assoc,
      mul_div_cancel_right₀ _ (speed_gap i hu)]
  rw [he]
  ring

theorem genuine_eq (i : Family) {u : State} (hu : u ∈ oblique) :
    genuine i u = relSpeed i u +
      ((gamma - 1) * sound u * (sqSpeed i u - alfven u) +
        sqSpeed i u * (sqSpeed i u - sound u)) /
      ((2 * sqSpeed i u - (sound u + alfven u + tang u)) * (2 * relSpeed i u)) := by
  rw [genuine, eigenvalue_deriv_column i i hu, ← sqSpeed_deriv_self i hu,
    mul_div_mul_left _ _ (dispersion_slope_ne i hu)]

/-- On both branches the derivative of the squared relative speed is positive. -/
theorem sqSpeed_deriv_pos (i : Family) {u : State} (hu : u ∈ oblique) :
    0 < fderiv ℝ (sqSpeed i) u (column i u) := by
  obtain ⟨ha, hd⟩ := sqSpeed_order i hu
  have hg : 0 < gamma - 1 := by norm_num [gamma]
  have hb : 0 < i.branch * (2 * sqSpeed i u - (sound u + alfven u + tang u)) := by
    rw [dispersion_slope, ← mul_assoc, ← sq, Family.branch_sq, one_mul]
    exact Real.sqrt_pos.mpr (disc_pos hu)
  refine pos_of_mul_pos_right ?_ hb.le
  rw [mul_assoc, sqSpeed_deriv_self i hu, mul_add, mul_left_comm i.branch,
    mul_left_comm i.branch (sqSpeed i u)]
  exact add_pos (mul_pos (mul_pos hg (sound_pos hu.1)) hd) (mul_pos (sqSpeed_pos i hu) ha)

/-- Multiplying by the signed speed avoids a sign choice in this inequality. -/
theorem genuine_mul_gt (i : Family) {u : State} (hu : u ∈ oblique) :
    sqSpeed i u < relSpeed i u * genuine i u := by
  rw [genuine, eigenvalue_deriv_column i i hu, mul_add, ← sq, relSpeed_sq i hu]
  apply lt_add_of_pos_right
  rw [← mul_div_assoc, mul_comm 2, mul_div_mul_left _ _ (relSpeed_ne i hu)]
  exact div_pos (sqSpeed_deriv_pos i hu) zero_lt_two

theorem genuine_sign (i : Family) {u : State} (hu : u ∈ oblique) :
    0 < relSpeed i u * genuine i u :=
  (sqSpeed_pos i hu).trans (genuine_mul_gt i hu)

theorem genuine_ne (i : Family) {u : State} (hu : u ∈ oblique) : genuine i u ≠ 0 := by
  exact right_ne_zero_of_mul (genuine_sign i hu).ne'

theorem genuine_direction (i : Family) {u : State} (hu : u ∈ oblique) :
    Real.sqrt (sqSpeed i u) < i.sign * genuine i u := by
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg (sqSpeed i u))
  rw [← sq, Real.sq_sqrt (sqSpeed_pos i hu).le, ← mul_assoc, mul_comm _ i.sign]
  exact genuine_mul_gt i hu

theorem genuine_abs_gt (i : Family) {u : State} (hu : u ∈ oblique) :
    |relSpeed i u| < |genuine i u| := by
  have h := genuine_direction i hu
  have hs : |i.sign| = 1 := by rcases i.sign_cases with e|e <;> simp [e]
  rw [relSpeed, abs_mul, hs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact h.trans_le (by simpa [abs_mul, hs] using le_abs_self (i.sign * genuine i u))

end
end MHDFourCusp.MHD
