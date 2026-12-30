import MHDFourCusp.Branches
import MHDFourCusp.Rates

/-!
# One longitudinal profile in primitive variables

The pressure bump and the longitudinal velocity are prescribed before any
family is selected. All projections below act on this same vector.
-/

set_option autoImplicit false

namespace MHDFourCusp.MHD
open scoped ContDiff
noncomputable section

def rest : State :=
  primitive (3/5) (fun _ => 0) (fun j => if j = 2 then 0 else 1) (Real.log (3/5))

def seed : State :=
  primitive 1 (fun j => if j = 0 then 1/10 else 0) (fun _ => 0) 0

def profile (x : ℝ) : State := Bump.ψ x • seed
def data (ε x : ℝ) : State := rest + ε • profile x

@[simp] theorem rest_p : rest p = 3/5 := rfl
@[simp] theorem rest_v (j : Fin 3) : rest (v j) = 0 := rfl
@[simp] theorem rest_mag0 : rest (mag 0) = 1 := rfl
@[simp] theorem rest_mag1 : rest (mag 1) = 1 := rfl
@[simp] theorem rest_mag2 : rest (mag 2) = 0 := rfl
@[simp] theorem rest_S : rest S = Real.log (3/5) := rfl

@[simp] theorem rho_rest : rho rest = 1 := by
  unfold rho
  rw [rest_p, rest_S, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 3/5),
    mul_inv_cancel₀ (by norm_num : (3:ℝ)/5 ≠ 0), Real.one_rpow]

@[simp] theorem sound_rest : sound rest = 1 := by norm_num [sound, gamma]
@[simp] theorem alfven_rest : alfven rest = 1 := by norm_num [alfven]
@[simp] theorem tang_rest : tang rest = 1 := by norm_num [tang]
@[simp] theorem disc_rest : disc rest = 5 := by norm_num [disc]

theorem rest_oblique : rest ∈ oblique := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < rest p
    norm_num
  · simp
  · simp

@[simp] theorem sqSpeed_rest (i : Family) : sqSpeed i rest = i.c^2 := by
  rw [sqSpeed, sound_rest, alfven_rest, tang_rest, disc_rest, i.c_sq]
  norm_num [Family.d]

@[simp] theorem relSpeed_rest (i : Family) : relSpeed i rest = i.c := by
  rw [relSpeed, sqSpeed_rest, Real.sqrt_sq_eq_abs, i.abs_c]
  rfl

@[simp] theorem eigenvalue_rest (i : Family) : eigenvalue i rest = i.c := by
  simp [eigenvalue]

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  Bump.smooth.smul contDiff_const

theorem profile_outside {x : ℝ} (hx : 1 ≤ |x|) : profile x = 0 := by
  simp [profile, Bump.outside hx]

theorem profile_compact : HasCompactSupport profile := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro x hx
  exact profile_outside (le_of_not_gt fun h => hx (abs_le.mp h.le))

theorem data_components (ε x : ℝ) :
    data ε x p = 3/5 + ε * Bump.ψ x ∧
    (∀ j, data ε x (v j) = if j = 0 then ε * Bump.ψ x / 10 else 0) ∧
    (∀ j, data ε x (mag j) = rest (mag j)) ∧ data ε x S = rest S := by
  simp [data, profile, seed, PiLp.add_apply, PiLp.smul_apply]
  intro j
  split <;> ring

theorem data_hasDerivAt (ε x : ℝ) :
    HasDerivAt (data ε) (ε • (deriv Bump.ψ x • seed)) x := by
  have h := ((contDiff_infty_iff_deriv.mp Bump.smooth).1 x).hasDerivAt
  exact ((h.smul_const seed).const_smul ε).const_add rest

theorem data_oblique {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : data ε x ∈ oblique := by
  obtain ⟨hp,_,hB,_⟩ := data_components ε x
  have hψ : 0 ≤ Bump.ψ x := by
    rcases lt_or_ge |x| 1 with hx | hx
    · exact (Bump.positive hx).le
    · exact (Bump.outside hx).ge
  have h : data ε x ∈ Ω := by
    change 0 < data ε x p
    rw [hp]
    positivity
  refine ⟨h, ?_, ?_⟩
  · rw [alfven, hB, rest_mag0, one_pow]
    exact one_div_pos.mpr (rho_pos h)
  · rw [tang, hB, hB, rest_mag1, rest_mag2]
    exact div_pos (by norm_num) (rho_pos h)

/-- At the right compression label the tangent to the initial curve has
zero magnetic part. Its image by the longitudinal symbol does not. -/
theorem magnetic_test (ε : ℝ) :
    longitudinal (data ε Bump.q) (deriv (data ε) Bump.q) (mag 1) = -ε * Bump.m / 10 := by
  rw [(data_hasDerivAt ε Bump.q).deriv, longitudinal, symbol_apply, coupling_magnetic,
    (data_components ε Bump.q).2.2.1 1, (data_components ε Bump.q).2.2.1 0]
  norm_num [seed, PiLp.smul_apply, Bump.deriv_q]
  ring

theorem no_simple_wave {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    longitudinal (data ε Bump.q) (deriv (data ε) Bump.q) ≠
      a • deriv (data ε) Bump.q := by
  intro h
  have hm := congrArg (fun z : State => z (mag 1)) h
  change longitudinal _ _ (mag 1) = _ at hm
  rw [magnetic_test, (data_hasDerivAt ε Bump.q).deriv] at hm
  simp [PiLp.smul_apply, seed, hε, Bump.m_pos.ne'] at hm

/-- The original datum cannot be passed to the upstream simple-wave
theorem, regardless of the proposed speed, center or state domain. -/
theorem no_profile {ε : ℝ} (hε : ε ≠ 0) (w : ℝ → ℝ) (x : ℝ) (W : Set State) :
    ¬ Cusp.Branch.Profile longitudinal (data ε) w x W :=
  fun h => no_simple_wave hε (w Bump.q) (h.wave Bump.q)

end
end MHDFourCusp.MHD
