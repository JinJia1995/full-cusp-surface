import MHDFourCusp.Symmetric
import MHDFourCusp.Family
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# The simple magnetosonic branches of the physical eight-component system

The quadratic is written in the square of the speed relative to the fluid.
The strict inequalities at the acoustic speed and the Alfvén speed ensure
that both the characteristic columns and their normalizations are smooth.
The eigenspace calculation uses the full state, including entropy and
the longitudinal component of the induction.
-/

set_option autoImplicit false

namespace MHDFourCusp.MHD
open scoped ContDiff
noncomputable section

def sound (u : State) := gamma * u p / rho u
def alfven (u : State) := (u (mag 0)) ^ 2 / rho u
def tang (u : State) := ((u (mag 1)) ^ 2 + (u (mag 2)) ^ 2) / rho u

def oblique : Set State := {u | u ∈ Ω ∧ 0 < alfven u ∧ 0 < tang u}

def disc (u : State) :=
  (sound u + alfven u + tang u) ^ 2 - 4 * sound u * alfven u

def sqSpeed (i : Family) (u : State) :=
  (sound u + alfven u + tang u + i.branch * Real.sqrt (disc u)) / 2

def relSpeed (i : Family) (u : State) := i.sign * Real.sqrt (sqSpeed i u)

def eigenvalue (i : Family) (u : State) := u (v 0) + relSpeed i u

/-- The normalization fixes the first velocity component to the relative speed. -/
def column (i : Family) (u : State) : State :=
  primitive (gamma * u p)
    (fun j => if j = 0 then relSpeed i u else
      -(u (mag 0) * relSpeed i u) / (rho u * (sqSpeed i u - alfven u)) * u (mag j))
    (fun j => if j = 0 then 0 else sqSpeed i u / (sqSpeed i u - alfven u) * u (mag j))
    0

@[simp] theorem column_p (i : Family) (u : State) : column i u p = gamma * u p := rfl
@[simp] theorem column_v0 (i : Family) (u : State) : column i u (v 0) = relSpeed i u := rfl
@[simp] theorem column_mag0 (i : Family) (u : State) : column i u (mag 0) = 0 := rfl
@[simp] theorem column_S (i : Family) (u : State) : column i u S = 0 := rfl

theorem column_v (i : Family) (u : State) {j : Fin 3} (hj : j ≠ 0) :
    column i u (v j) =
      -(u (mag 0) * relSpeed i u) / (rho u * (sqSpeed i u - alfven u)) * u (mag j) :=
  if_neg hj

theorem column_mag (i : Family) (u : State) {j : Fin 3} (hj : j ≠ 0) :
    column i u (mag j) = sqSpeed i u / (sqSpeed i u - alfven u) * u (mag j) :=
  if_neg hj

theorem sound_pos {u : State} (hu : u ∈ Ω) : 0 < sound u :=
  div_pos (mul_pos gamma_pos hu) (rho_pos hu)

theorem disc_pos {u : State} (hu : u ∈ oblique) : 0 < disc u := by
  unfold disc
  have ha := sound_pos hu.1
  have hd := hu.2.1
  have he := hu.2.2
  nlinarith [sq_nonneg (sound u - alfven u), mul_pos ha he, mul_pos hd he]

theorem sqSpeed_pos (i : Family) {u : State} (hu : u ∈ oblique) :
    0 < sqSpeed i u := by
  have ha := sound_pos hu.1
  have hd := hu.2.1
  have he := hu.2.2
  have hbig : Real.sqrt (disc u) < sound u + alfven u + tang u := by
    rw [Real.sqrt_lt (disc_pos hu).le (by positivity)]
    unfold disc
    linarith [mul_pos ha hd]
  unfold sqSpeed
  rcases i.branch_cases with h|h <;> rw [h] <;> linarith [Real.sqrt_nonneg (disc u)]

theorem sqSpeed_eq (i : Family) {u : State} (hu : u ∈ oblique) :
    (sqSpeed i u - sound u) * (sqSpeed i u - alfven u) = sqSpeed i u * tang u := by
  have hs : (i.branch * Real.sqrt (disc u))^2 =
      (sound u + alfven u + tang u)^2 - 4 * sound u * alfven u := by
    rw [mul_pow, i.branch_sq, one_mul, Real.sq_sqrt (disc_pos hu).le]
    rfl
  unfold sqSpeed
  linarith only [hs]

theorem relSpeed_sq (i : Family) {u : State} (hu : u ∈ oblique) :
    relSpeed i u ^ 2 = sqSpeed i u := by
  rw [relSpeed, mul_pow, i.sign_sq, one_mul, Real.sq_sqrt (sqSpeed_pos i hu).le]

theorem relSpeed_ne (i : Family) {u : State} (hu : u ∈ oblique) : relSpeed i u ≠ 0 := by
  intro h
  have e := relSpeed_sq i hu
  rw [h, zero_pow (by decide : 2 ≠ 0)] at e
  exact (sqSpeed_pos i hu).ne e

theorem speed_gap (i : Family) {u : State} (hu : u ∈ oblique) :
    sqSpeed i u - alfven u ≠ 0 := by
  intro hn
  have h := sqSpeed_eq i hu
  rw [hn, mul_zero] at h
  exact (mul_pos (sqSpeed_pos i hu) hu.2.2).ne h


/-- The fast root is above both sound and Alfvén speeds squared. The slow root
is below both. A single sign convention records the two strict comparisons. -/
theorem sqSpeed_order (i : Family) {u : State} (hu : u ∈ oblique) :
    0 < i.branch * (sqSpeed i u - sound u) ∧
    0 < i.branch * (sqSpeed i u - alfven u) := by
  have root : Real.sqrt (disc u) ^ 2 = (sound u + alfven u + tang u)^2 - 4 * sound u * alfven u := Real.sq_sqrt (disc_pos hu).le
  have r := Real.sqrt_nonneg (disc u)
  have aux (x : ℝ) (hx : (sound u + alfven u + tang u - 2*x)^2 <
      Real.sqrt (disc u) ^ 2) : 0 < i.branch * (sqSpeed i u - x) := by
    have h := sq_lt_sq.mp hx
    rw [abs_of_nonneg r] at h
    obtain ⟨hl,hr⟩ := abs_lt.mp h
    unfold sqSpeed
    rcases i.branch_cases with h|h <;> rw [h] <;> linarith
  exact ⟨aux _ (by linarith only [root, mul_pos (sound_pos hu.1) hu.2.2]),
    aux _ (by linarith only [root, mul_pos hu.2.1 hu.2.2])⟩

theorem sound_smooth {u : State} (hu : u ∈ Ω) : ContDiffAt ℝ ∞ sound u :=
  (contDiffAt_const.mul (coord_smooth p u)).div (rho_smooth hu) (rho_pos hu).ne'

theorem alfven_smooth {u : State} (hu : u ∈ Ω) : ContDiffAt ℝ ∞ alfven u :=
  ((coord_smooth (mag 0) u).pow 2).div (rho_smooth hu) (rho_pos hu).ne'

theorem tang_smooth {u : State} (hu : u ∈ Ω) : ContDiffAt ℝ ∞ tang u :=
  (((coord_smooth (mag 1) u).pow 2).add ((coord_smooth (mag 2) u).pow 2)).div
    (rho_smooth hu) (rho_pos hu).ne'

theorem oblique_open : IsOpen oblique := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  refine Filter.inter_mem (domain_open.mem_nhds hu.1) (Filter.inter_mem ?_ ?_)
  · exact (alfven_smooth hu.1).continuousAt (lt_mem_nhds hu.2.1)
  · exact (tang_smooth hu.1).continuousAt (lt_mem_nhds hu.2.2)

theorem disc_smooth {u : State} (hu : u ∈ Ω) : ContDiffAt ℝ ∞ disc u :=
  ((((sound_smooth hu).add (alfven_smooth hu)).add (tang_smooth hu)).pow 2).sub
    ((contDiffAt_const.mul (sound_smooth hu)).mul (alfven_smooth hu))

theorem sqSpeed_smooth (i : Family) {u : State} (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (sqSpeed i) u := by
  have h := ((sound_smooth hu.1).add (alfven_smooth hu.1)).add (tang_smooth hu.1)
  exact (h.add (contDiffAt_const.mul ((disc_smooth hu.1).sqrt (disc_pos hu).ne'))).div_const _

theorem relSpeed_smooth (i : Family) {u : State} (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (relSpeed i) u :=
  contDiffAt_const.mul ((sqSpeed_smooth i hu).sqrt (sqSpeed_pos i hu).ne')

theorem eigenvalue_smooth (i : Family) {u : State} (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (eigenvalue i) u :=
  (coord_smooth (v 0) u).add (relSpeed_smooth i hu)

theorem column_smooth (i : Family) {u : State} (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (column i) u := by
  have hg := (sqSpeed_smooth i hu).sub (alfven_smooth hu.1)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot => ℝ)
  suffices hd : ContDiffAt ℝ ∞ (fun w => e (column i w)) u from
    by simpa using e.symm.contDiff.contDiffAt.comp u hd
  apply contDiffAt_pi.mpr
  rintro (_ | j | j | _)
  · exact contDiffAt_const.mul (coord_smooth p u)
  · change ContDiffAt ℝ ∞ (fun w => column i w (v j)) u
    by_cases hj : j = 0
    · subst j
      simp only [column_v0]
      exact relSpeed_smooth i hu
    · simp only [column_v i _ hj]
      exact ((((coord_smooth (mag 0) u).mul (relSpeed_smooth i hu)).neg.div
        ((rho_smooth hu.1).mul hg) (mul_ne_zero (rho_pos hu.1).ne' (speed_gap i hu))).mul
        (coord_smooth (mag j) u))
  · change ContDiffAt ℝ ∞ (fun w => column i w (mag j)) u
    by_cases hj : j = 0
    · subst j
      simp only [column_mag0]
      exact contDiffAt_const
    · simp only [column_mag i _ hj]
      exact ((sqSpeed_smooth i hu).div hg (speed_gap i hu)).mul (coord_smooth (mag j) u)
  · exact contDiffAt_const

theorem column_ne (i : Family) {u : State} (hu : u ∈ Ω) : column i u ≠ 0 := by
  intro h
  have he : column i u p = 0 := by rw [h]; rfl
  exact (mul_pos gamma_pos (show 0 < u p from hu)).ne' he

private theorem normal_force (i : Family) {u : State} (hu : u ∈ oblique) :
    (rho u)⁻¹ * total u (column i u) = sqSpeed i u := by
  have hr := speed_gap i hu
  have he : sqSpeed i u - sound u = sqSpeed i u / (sqSpeed i u - alfven u) * tang u := by
    rw [div_mul_eq_mul_div, eq_div_iff hr]
    exact sqSpeed_eq i hu
  calc
    _ = sound u + sqSpeed i u / (sqSpeed i u - alfven u) * tang u := by
      rw [total_apply, Fin.sum_univ_three, column_p, column_mag0, column_mag i _ (by decide : (1 : Fin 3) ≠ 0),
        column_mag i _ (by decide : (2 : Fin 3) ≠ 0), sound, tang]
      simp only [div_eq_mul_inv]
      ring
    _ = sqSpeed i u := by linarith only [he]

private theorem magnetic_force (i : Family) {u : State} (hu : u ∈ oblique)
    {j : Fin 3} (hj : j ≠ 0) :
    (rho u)⁻¹ * (0 - u (mag 0) * column i u (mag j)) =
      relSpeed i u * column i u (v j) := by
  rw [column_mag i u hj, column_v i u hj, ← relSpeed_sq i hu]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem induction_force (i : Family) {u : State} (hu : u ∈ oblique)
    {j : Fin 3} (hj : j ≠ 0) :
    u (mag j) * relSpeed i u - u (mag 0) * column i u (v j) =
      relSpeed i u * column i u (mag j) := by
  have h := speed_gap i hu
  rw [column_v i _ hj, column_mag i _ hj]
  calc
    _ = relSpeed i u * u (mag j) * (1 + alfven u / (sqSpeed i u - alfven u)) := by
      simp only [alfven, div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [one_add_div h]
      ring

theorem coupling_column (i : Family) {u : State} (hu : u ∈ oblique) :
    coupling 0 u (column i u) = relSpeed i u • column i u := by
  apply PiLp.ext
  rintro (_ | j | j | _)
  · change coupling 0 u (column i u) p = relSpeed i u * column i u p
    rw [coupling_pressure, column_p, column_v0, mul_comm]
  · change coupling 0 u (column i u) (v j) = relSpeed i u * column i u (v j)
    rw [coupling_velocity]
    split
    · subst j
      rw [column_mag0, mul_zero, sub_zero, normal_force i hu, column_v0,
        ← sq, relSpeed_sq i hu]
    · exact magnetic_force i hu ‹_›
  · change coupling 0 u (column i u) (mag j) = relSpeed i u * column i u (mag j)
    rw [coupling_magnetic, column_v0]
    by_cases hj : j = 0
    · subst j
      rw [column_mag0, column_v0, mul_zero, sub_self]
    · exact induction_force i hu hj
  · change coupling 0 u (column i u) S = relSpeed i u * column i u S
    rw [coupling_entropy, column_S, mul_zero]

/-- Right eigenvector for the physical, normalized longitudinal operator. -/
theorem column_eigen (i : Family) {u : State} (hu : u ∈ oblique) :
    longitudinal u (column i u) = eigenvalue i u • column i u := by
  rw [longitudinal, symbol, eigenvalue, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, coupling_column i hu, add_smul]

/-- An eigenvector for a magnetosonic root is uniquely determined by
its first velocity component. Here we verify the homogeneous case. -/
theorem eigen_zero (i : Family) {u : State} (hu : u ∈ oblique)
    (z : State) (hz : longitudinal u z = eigenvalue i u • z) (hv : z (v 0) = 0) :
    z = 0 := by
  have eq (k : Slot) : coupling 0 u z k = relSpeed i u * z k := by
    have h : symbol 0 u z k = (u (v 0) + relSpeed i u) * z k := by
      change longitudinal u z k = _
      rw [hz]
      rfl
    rw [symbol_apply] at h
    linarith only [h]
  have hn := relSpeed_ne i hu
  have mag_zero (j : Fin 3) : z (mag j) = 0 := by
    have hm := eq (mag j)
    rw [coupling_magnetic, hv, mul_zero] at hm
    by_cases hj : j = 0
    · subst j
      rw [hv, mul_zero, sub_zero] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_left hn
    have hw := eq (v j)
    rw [coupling_velocity, if_neg hj] at hw
    have hk : (sqSpeed i u - alfven u) * z (mag j) = 0 := by
      rw [← relSpeed_sq i hu, alfven, div_eq_mul_inv]
      linarith only [congrArg (fun t : ℝ => relSpeed i u * t) hm,
        congrArg (fun t : ℝ => u (mag 0) * t) hw]
    exact (mul_eq_zero.mp hk).resolve_left (speed_gap i hu)
  apply PiLp.ext
  rintro (_ | j | j | _)
  · have h := eq p
    rw [coupling_pressure, hv, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hn
  · by_cases hj : j = 0
    · subst j
      exact hv
    have h := eq (v j)
    rw [coupling_velocity, if_neg hj, mag_zero, mul_zero, sub_zero, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hn
  · exact mag_zero j
  · have h := eq S
    rw [coupling_entropy] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hn

theorem eigen_multiple (i : Family) {u : State} (hu : u ∈ oblique)
    (z : State) (hz : longitudinal u z = eigenvalue i u • z) :
    z = (z (v 0) / relSpeed i u) • column i u := by
  apply sub_eq_zero.mp
  apply eigen_zero i hu
  · rw [map_sub, map_smul, hz, column_eigen i hu, smul_sub, smul_comm (eigenvalue i u)]
  · change z (v 0) - (z (v 0) / relSpeed i u) * column i u (v 0) = 0
    rw [column_v0, div_mul_cancel₀ _ (relSpeed_ne i hu), sub_self]

/-- Simplicity in the exact form needed by the upstream branch construction. -/
theorem eigen_simple (i : Family) {u : State} (hu : u ∈ oblique) :
    ∀ z : State, longitudinal u z = eigenvalue i u • z → ∃ a : ℝ, z = a • column i u :=
  fun z hz => ⟨_, eigen_multiple i hu z hz⟩

theorem sign_relSpeed (i : Family) {u : State} (hu : u ∈ oblique) :
    0 < i.sign * relSpeed i u := by
  rw [relSpeed, ← mul_assoc, ← sq, i.sign_sq, one_mul]
  exact Real.sqrt_pos.2 (sqSpeed_pos i hu)

/-- The signed relative speed is strictly on the indicated side of the
Alfvén speed. This supplies a gap also for each interior family. -/
theorem alfven_order (i : Family) {u : State} (hu : u ∈ oblique) :
    0 < i.branch * (i.sign * relSpeed i u - Real.sqrt (alfven u)) := by
  have hs := (sqSpeed_order i hu).2
  rw [relSpeed, ← mul_assoc, ← sq, i.sign_sq, one_mul]
  rcases i.branch_cases with h|h
  · rw [h, one_mul, sub_pos] at hs ⊢
    exact Real.sqrt_lt_sqrt hu.2.1.le hs
  · rw [h, neg_one_mul, neg_sub, sub_pos] at hs ⊢
    exact Real.sqrt_lt_sqrt (sqSpeed_pos i hu).le hs

theorem eigenvalue_strict {i j : Family} {u : State} (hu : u ∈ oblique)
    (h : i.index < j.index) : eigenvalue i u < eigenvalue j u := by
  apply add_lt_add_left
  have hi := sign_relSpeed i hu
  have hj := sign_relSpeed j hu
  have hia := alfven_order i hu
  have hja := alfven_order j hu
  cases i <;> cases j <;> norm_num [Family.index] at h <;>
    simp only [Family.sign, Family.branch] at hi hj hia hja <;> linarith

theorem eigenvalue_injective {u : State} (hu : u ∈ oblique) :
    Function.Injective (fun i => eigenvalue i u) := by
  intro i j h
  rcases lt_trichotomy i.index j.index with lt|eq|gt
  · exact ((eigenvalue_strict hu lt).ne h).elim
  · exact Family.index_injective eq
  · exact ((eigenvalue_strict hu gt).ne h.symm).elim

/-- The left row is obtained from the symmetrizer, with its scale
fixed by pairing against the right column. -/
def magnetosonicRow (i : Family) (u : State) : Row :=
  (metric u (column i u) (column i u))⁻¹ • metric u (column i u)

theorem magnetosonicRow_apply (i : Family) (u z : State) :
    magnetosonicRow i u z = metric u (column i u) z / metric u (column i u) (column i u) := by
  simp only [magnetosonicRow, ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

theorem magnetosonicRow_smooth (i : Family) {u : State} (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (magnetosonicRow i) u := by
  have hm := (metric_smooth hu.1).clm_apply (column_smooth i hu)
  have hd := hm.clm_apply (column_smooth i hu)
  exact (hd.inv (metric_pos hu.1 _ (column_ne i hu.1)).ne').smul hm

theorem magnetosonicRow_eigen (i : Family) {u : State} (hu : u ∈ oblique) (z : State) :
    magnetosonicRow i u (longitudinal u z) = eigenvalue i u * magnetosonicRow i u z := by
  rw [magnetosonicRow_apply, magnetosonicRow_apply, ← symmetric.adjA _ hu.1,
    column_eigen i hu, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_div_assoc]

theorem magnetosonicRow_normalized (i : Family) {u : State} (hu : u ∈ Ω) :
    magnetosonicRow i u (column i u) = 1 := by
  rw [magnetosonicRow_apply, div_self (metric_pos hu _ (column_ne i hu)).ne']

theorem magnetosonicRow_pair (i j : Family) {u : State} (hu : u ∈ oblique) :
    magnetosonicRow i u (column j u) = if i = j then 1 else 0 := by
  split
  · subst j
    exact magnetosonicRow_normalized i hu.1
  · have h := magnetosonicRow_eigen i hu (column j u)
    rw [column_eigen j hu, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr h.symm))).resolve_left
      (sub_ne_zero.mpr ((eigenvalue_injective hu).ne ‹i ≠ j›))

end
end MHDFourCusp.MHD
