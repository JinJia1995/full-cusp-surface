import MHDFourCusp.GeneralSpectrum
import MHDFourCusp.Localization
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# One physical plane perturbation and the general initial test

All four projected slopes use the same vector-valued function. A
longitudinally varying tangential induction is allowed. In particular
its variation must be retained when computing the physical rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp Filter Set Topology
open scoped ContDiff

def data (b : ℝ) (φ : ℝ → State) (ε x : ℝ) := background b + ε • φ x

def datum (b : ℝ) (φ : ℝ → State) (ε : ℝ) (ξ : Strip.Point 2 → State)
    (x : Strip.Point 2) := data b φ ε (x 0) + ξ x

def projection (b : ℝ) (φ : ℝ → State) (i : Family) (x : ℝ) :=
  magnetosonicRow i (background b) (φ x)

def rate (b : ℝ) (φ : ℝ → State) (i : Family) :=
  -sInf (range (compression (background b) φ i))

def arrival (b : ℝ) (φ : ℝ → State) (i : Family) := 1 / rate b φ i

variable {b : ℝ} {φ : ℝ → State} {a τ : Family → ℝ}

theorem tangent (h : PlaneProfile φ) (x : ℝ) : φ x ∈ PlaneBlock.tangent := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2.2 x
  exact ⟨h₁,h₄,h₃,h₂⟩

theorem data_plane (h : PlaneProfile φ) (b ε x : ℝ) :
    PlaneBlock.Plane b (data b φ ε x) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2.2 x
  simp [PlaneBlock.Plane,data,PiLp.add_apply,PiLp.smul_apply,h₁,h₂,h₃,h₄]

theorem data_smooth (h : PlaneProfile φ) (b ε : ℝ) : ContDiff ℝ ∞ (data b φ ε) :=
  contDiff_const.add (contDiff_const.smul h.1)

theorem data_deriv (h : PlaneProfile φ) (b ε x : ℝ) :
    HasDerivAt (data b φ ε) (ε • deriv φ x) x :=
  (((h.1.differentiable (by simp) x).hasDerivAt).const_smul ε).const_add (background b)

theorem derivative_tangent (h : PlaneProfile φ) (x : ℝ) :
    deriv φ x ∈ PlaneBlock.tangent := by
  have hs := (data_deriv h 1 1 x)
  have ht := PlaneBlock.derivative_tangent hs.differentiableAt
    (Eventually.of_forall (data_plane h 1 1)) 1
  rw [← deriv_fderiv,ContinuousLinearMap.smulRight_apply,hs.deriv] at ht
  simpa using ht

theorem projection_smooth (h : PlaneProfile φ) (b : ℝ) (i : Family) :
    ContDiff ℝ ∞ (projection b φ i) :=
  (magnetosonicRow i (background b)).contDiff.comp h.1

theorem projection_deriv (h : PlaneProfile φ) (b : ℝ) (i : Family) (x : ℝ) :
    deriv (projection b φ i) x = magnetosonicRow i (background b) (deriv φ x) :=
  ((magnetosonicRow i (background b)).hasFDerivAt.comp_hasDerivAt x
    (h.1.differentiable (by simp) x).hasDerivAt).deriv

theorem initial_modes (hb : b ∈ fields) (h : PlaneProfile φ) (x : ℝ) :
    φ x = ∑ i, projection b φ i x • column i (background b) :=
  PlaneBlock.decompose (background_oblique hb) (background_mag2 b) (tangent h x)

theorem initial_derivative (hb : b ∈ fields) (h : PlaneProfile φ) (ε x : ℝ) :
    deriv (data b φ ε) x = ∑ i,
      (ε * deriv (projection b φ i) x) • column i (background b) := by
  rw [(data_deriv h b ε x).deriv]
  conv_lhs => rw [PlaneBlock.decompose (background_oblique hb)
    (background_mag2 b) (derivative_tangent h x),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,projection_deriv h]

/-- At nonzero amplitude the unscaled derivative is paired with each
row of the symbol at the actual initial state. -/
theorem actual_derivative (h : PlaneProfile φ) {ε x : ℝ} (hu : data b φ ε x ∈ oblique) :
    deriv (data b φ ε) x = ∑ i,
      (ε * magnetosonicRow i (data b φ ε x) (deriv φ x)) • column i (data b φ ε x) := by
  rw [(data_deriv h b ε x).deriv]
  conv_lhs => rw [PlaneBlock.decompose hu (data_plane h b ε x).2.2.2
    (derivative_tangent h x),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]

theorem compression_deriv (h : PlaneProfile φ) (b : ℝ) (i : Family) (x : ℝ) :
    compression (background b) φ i x =
      genuine i (background b) * magnetosonicRow i (background b) (deriv φ x) := by
  change genuine i (background b) * deriv (projection b φ i) x = _
  rw [projection_deriv h]

/-- The pressure and tangential induction slots have equal weight at
the background. The factor two is the full symmetrizer mass. -/
theorem compression_formula (hb : b ∈ fields) (h : PlaneProfile φ) (i : Family) (x : ℝ) :
    compression (background b) φ i x =
      (c b i/2*(3-1/(3*(1+w b i^2)))) *
      ((deriv φ x p + c b i*deriv φ x (v 0) + (-(b*w b i)/c b i)*deriv φ x (v 1) +
        w b i*deriv φ x (mag 1)) / (2*(1+w b i^2))) := by
  rw [compression_deriv h,pressure_genuine i hb,pressure_dual i hb]

theorem divergence (h : PlaneProfile φ) (b ε : ℝ) {ξ : Strip.Point 2 → State}
    {x : Strip.Point 2} (hξ : DifferentiableAt ℝ ξ x) :
    Divergence.datumDiv (datum b φ ε ξ) x = Divergence.datumDiv ξ x := by
  let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  have hd := (((data_deriv h b ε (p₀ x)).hasFDerivAt.comp x p₀.hasFDerivAt).add
    hξ.hasFDerivAt).fderiv
  have hm := ((PlaneBlock.mem_tangent _).mp (derivative_tangent h (p₀ x))).1
  unfold Divergence.datumDiv
  rw [show datum b φ ε ξ = (fun z => (data b φ ε ∘ p₀) z + ξ z) from rfl,hd]
  apply Finset.sum_congr rfl
  intro i _
  cases i using Fin.cases with
  | zero =>
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
        PiLp.add_apply,PiLp.smul_apply,hm,smul_zero,zero_add]
  | succ i =>
      simp [ContinuousLinearMap.smulRight_apply,p₀,Pi.single_apply,PiLp.add_apply]

theorem rate_at (i : Family)
    (hm : ∀ x, x ≠ a i →
      compression (background b) φ i (a i) < compression (background b) φ i x) :
    rate b φ i = -compression (background b) φ i (a i) := by
  have hl : IsLeast (range (compression (background b) φ i))
      (compression (background b) φ i (a i)) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨x,rfl⟩
    rcases eq_or_ne x (a i) with rfl|he
    · exact le_rfl
    · exact (hm x he).le
  rw [rate,hl.csInf_eq]

/-- Fermat's condition in the existing localization interface follows
from the prescribed strict minimum without an extra initial hypothesis. -/
theorem test (hb : b ∈ fields) (h : PlaneProfile φ)
    (hk : ∀ i, 0 < rate b φ i)
    (hm : ∀ i x, x ≠ a i →
      compression (background b) φ i (a i) < compression (background b) φ i x)
    (hcurv : ∀ i, 0 < deriv (deriv (compression (background b) φ i)) (a i))
    (hgap : ∀ i j, i ≠ j →
      2*|arrival b φ i-arrival b φ j| < |c b i*arrival b φ i-c b j*arrival b φ j|) :
    InitialTest (background b) φ a (arrival b φ) := by
  refine ⟨background_oblique hb,h,?_,hm,?_,hcurv,?_,hgap⟩
  · intro i
    exact neg_pos.mp ((hk i).trans_eq (rate_at (a := a) i (hm i)))
  · intro i
    have hl : IsLocalMin (compression (background b) φ i) (a i) := by
      filter_upwards with x
      rcases eq_or_ne x (a i) with rfl|he
      · exact le_rfl
      · exact (hm i x he).le
    exact hl.deriv_eq_zero
  · intro i
    rw [arrival,rate_at (a := a) i (hm i)]

theorem location_order (hb : b ∈ fields) (h : InitialTest (background b) φ a τ)
    {i j : Family} (hij : i.index < j.index) :
    2*|τ i-τ j| < c b j*τ j - c b i*τ i := by
  have hne : i ≠ j := fun he => hij.ne (congrArg Family.index he)
  have hm : 2*|τ i-τ j| < |c b j*τ j - c b i*τ i| := by
    rw [abs_sub_comm (c b j*τ j)]
    exact h.margin i j hne
  have h₁ : c b i < c b j := eigenvalue_strict (background_oblique hb) hij
  have h₂ : c b i * (τ i - τ j) ≤ 2*|τ i-τ j| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_c i hb).le.trans (by norm_num)) (abs_nonneg _)
  rcases lt_abs.mp hm with hp|hn
  · exact hp
  · linarith only [hn,h₂,mul_pos (sub_pos.mpr h₁) (h.time_pos j)]

@[simp] theorem data_one : data 1 profile = MHD.data := by
  funext ε x
  rw [data,background_one]
  rfl

@[simp] theorem rate_one (i : Family) : rate 1 profile i = i.k := by
  rw [rate,background_one]
  have h := rate_at (b := 1) (φ := profile) (a := firstLabel) i
    (by rw [background_one]; exact initial_test.strict i)
  rw [rate,background_one,(compression_minimum i).1,neg_neg] at h
  exact h

@[simp] theorem arrival_one (i : Family) : arrival 1 profile i = i.τ := by
  rw [arrival,rate_one]
  rfl

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.actual_derivative
#print axioms MHDFourCusp.MHD.General.compression_formula
#print axioms MHDFourCusp.MHD.General.divergence
#print axioms MHDFourCusp.MHD.General.test
#print axioms MHDFourCusp.MHD.General.location_order
#print axioms MHDFourCusp.MHD.General.arrival_one
