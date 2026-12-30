import MHDFourCusp.ConeSpeed
import ColumnFlux
import Multiplier

/-!
# The normal multiplier in the MHD pressure chart

The normal operator is the full MHD pencil minus the chosen speed.
Its quadratic form is bounded directly from the coordinate speed
bounds, including the two terms containing the graph slopes. This
gives a numerical smallness condition on the cutoff for any of the
four branches. The flux calculation uses the unmodified transverse
matrices and keeps the resulting cross term in the volume integral.

All identities are pointwise. There is no division by the spacing J.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy
open Cusp
open Cusp.LocalEnergy (Form sliceDeriv)
open scoped ContDiff

abbrev Slope := Fin 2 → ℝ
abbrev Mat := State →L[ℝ] State

def normal (u : State) (K : Slope) (Λ : ℝ) : Mat :=
  Branch.pencil longitudinal transverse (u,K) - Λ • ContinuousLinearMap.id ℝ State

def H (u : State) (K : Slope) (Λ m : ℝ) : Mat :=
  ContinuousLinearMap.id ℝ State - m • normal u K Λ

def axis (u : State) (j : Fin 3) := |u (v j)| + ConeSpeed.speed u
def radius (u : State) (K : Slope) := ∑ j, |graphNormal K j| * axis u j
def bound (u : State) (K : Slope) (Λ : ℝ) := radius u K + |Λ|
def size (u z : State) := Real.sqrt (metric u z z)

section
variable {u : State} {K : Slope} {Λ m : ℝ}

theorem H_apply (z : State) : H u K Λ m z = z - m • normal u K Λ z := rfl

theorem normal_adj (hu : u ∈ Ω) (z w : State) :
    metric u (normal u K Λ z) w = metric u z (normal u K Λ w) := by
  simp only [normal, pencil_eq, directional, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sub, map_sum,
    map_smul, ContinuousLinearMap.id_apply, symbol_adj _ hu]

theorem H_adj (hu : u ∈ Ω) (z w : State) :
    metric u (H u K Λ m z) w = metric u z (H u K Λ m w) := by
  simp only [H_apply, map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, normal_adj hu]

theorem pencil_bound (hu : u ∈ Ω) (K : Slope) (z : State) :
    |metric u (Branch.pencil longitudinal transverse (u,K) z) z| ≤
      radius u K * metric u z z := by
  simp only [pencil_eq, directional, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, radius, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ConeSpeed.symbol_bound j hu z) (abs_nonneg _)

theorem normal_bound (hu : u ∈ Ω) (K : Slope) (Λ : ℝ) (z : State) :
    |metric u (normal u K Λ z) z| ≤ bound u K Λ * metric u z z := by
  simp only [normal, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_sub, map_smul, smul_eq_mul, bound, add_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (ConeSpeed.metric_nonneg hu z)]
  exact add_le_add (pencil_bound hu K z) le_rfl

/-- This bound applies to any real eigenpair of the tilted pencil. -/
theorem speed_bound (hu : u ∈ Ω) {R : State} (hr : R ≠ 0)
    (hR : normal u K Λ R = 0) : |Λ| ≤ radius u K := by
  have eq : Branch.pencil longitudinal transverse (u,K) R = Λ • R := sub_eq_zero.mp hR
  have hb := pencil_bound hu K R
  rw [eq, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (ConeSpeed.metric_nonneg hu R)] at hb
  exact le_of_mul_le_mul_right hb (metric_pos hu R hr)

theorem radius_bound (ha : ∀ j, axis u j ≤ 2) (hk : ∀ i, |K i| ≤ 1) :
    radius u K ≤ 6 := by
  have hg (j) : |graphNormal K j| ≤ 1 := by
    cases j using Fin.cases with
    | zero => simp [graphNormal]
    | succ i => simpa [graphNormal] using hk i
  calc
    _ ≤ ∑ _j : Fin 3, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
      have hh := mul_le_mul_of_nonneg_left (ha j) (abs_nonneg (graphNormal K j))
      linarith only [hh, hg j]
    _ = _ := by norm_num

/-- It suffices to choose νδ ≤ 1/48 in a unit slope box with all
three coordinate speed bounds at most two. -/
theorem small_cutoff (hu : u ∈ Ω) (ha : ∀ j, axis u j ≤ 2) (hk : ∀ i, |K i| ≤ 1)
    {R : State} (hr : R ≠ 0) (hR : normal u K Λ R = 0)
    {ν δ cut : ℝ} (hν : 0 ≤ ν) (hcut : |cut| ≤ 2 * δ) (hδ : ν * δ ≤ 1/48) :
    |ν * cut| * bound u K Λ ≤ 1/2 := by
  have hb : bound u K Λ ≤ 12 := by
    unfold bound
    linarith only [speed_bound hu hr hR, radius_bound ha hk]
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
  rw [abs_mul, abs_of_nonneg hν]
  linarith only [mul_le_mul_of_nonneg_left hcut hν, hδ]

theorem coercive (hu : u ∈ Ω) (hm : |m| * bound u K Λ ≤ 1/2) (z : State) :
    1/2 * metric u z z ≤ metric u z (H u K Λ m z) ∧
    metric u z (H u K Λ m z) ≤ 3/2 * metric u z z := by
  have h : |m * metric u (normal u K Λ z) z| ≤ 1/2 * metric u z z := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (normal_bound hu K Λ z) (abs_nonneg m)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (ConeSpeed.metric_nonneg hu z)
  rw [H_apply, map_sub, map_smul, smul_eq_mul, metric_comm u z (normal _ _ _ _)]
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]


private theorem size_sq (hu : u ∈ Ω) (z : State) : size u z ^ 2 = metric u z z :=
  Real.sq_sqrt (ConeSpeed.metric_nonneg hu z)

private theorem size_pos (hu : u ∈ Ω) {z : State} (hz : z ≠ 0) : 0 < size u z :=
  Real.sqrt_pos.mpr (metric_pos hu z hz)

theorem size_nonneg (u z : State) : 0 ≤ size u z := Real.sqrt_nonneg _

variable {P : Mat} {L : ℝ}

private theorem polar (hs : ∀ z w, metric u (P z) w = metric u z (P w))
    (hb : ∀ z, |metric u (P z) z| ≤ L * metric u z z) (z w : State) :
    2 * |metric u (P z) w| ≤ L * (metric u z z + metric u w w) := by
  have h₁ : metric u (P (z+w)) (z+w) - metric u (P (z-w)) (z-w) =
      4 * metric u (P z) w := by
    simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    rw [hs w z, metric_comm u w (P z)]
    ring
  have h₂ : metric u (z+w) (z+w) + metric u (z-w) (z-w) =
      2 * (metric u z z + metric u w w) := by
    simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    ring
  have h := (abs_sub (metric u (P (z+w)) (z+w)) (metric u (P (z-w)) (z-w))).trans
    (add_le_add (hb _) (hb _))
  rw [h₁, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), ← mul_add, h₂] at h
  linarith only [h]

/-- Rescale the two arguments before polarization. The estimate uses the
current MHD metric, without a Euclidean change of norm. -/
theorem mixed_bound (hu : u ∈ Ω)
    (hs : ∀ z w, metric u (P z) w = metric u z (P w))
    (hb : ∀ z, |metric u (P z) z| ≤ L * metric u z z) (z w : State) :
    |metric u (P z) w| ≤ L * size u z * size u w := by
  by_cases hz : z = 0
  · simp [hz, size]
  by_cases hw : w = 0
  · simp [hw, size]
  have hp := polar hs hb (size u w • z) (size u z • w)
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (size_nonneg _ _), ← size_sq hu] at hp
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2)
    (size_pos hu hz)) (size_pos hu hw))
  linarith only [hp]

theorem image_bound (hu : u ∈ Ω)
    (hs : ∀ z w, metric u (P z) w = metric u z (P w))
    (hb : ∀ z, |metric u (P z) z| ≤ L * metric u z z) (z : State) :
    size u (P z) ≤ L * size u z := by
  by_cases hz : P z = 0
  · have hn : 0 ≤ L * size u z := by
      by_cases h₀ : z = 0
      · simp [h₀, size]
      have h := (abs_nonneg _).trans (hb z)
      exact mul_nonneg (nonneg_of_mul_nonneg_left h (metric_pos hu z h₀)) (size_nonneg _ _)
    simpa [hz, size] using hn
  have hp := mixed_bound hu hs hb z (P z)
  rw [abs_of_nonneg (ConeSpeed.metric_nonneg hu _), ← size_sq hu, sq] at hp
  exact le_of_mul_le_mul_right hp (size_pos hu hz)

theorem cross_bound (hu : u ∈ Ω) (hm : |m| * bound u K Λ ≤ 1/2)
    (ha : ∀ j, axis u j ≤ 2) (i : Fin 2) (z w : State) :
    |metric u (z - H u K Λ m z) (transverse i u w)| ≤ size u z * size u w := by
  have hD : size u (transverse i u w) ≤ 2 * size u w :=
    (image_bound hu (symbol_adj i.succ hu) (ConeSpeed.symbol_bound i.succ hu) w).trans
      (mul_le_mul_of_nonneg_right (ha _) (size_nonneg _ _))
  rw [H_apply, sub_sub_cancel, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul]
  apply (mul_le_mul_of_nonneg_left
    (mixed_bound hu (normal_adj hu) (normal_bound hu K Λ) z (transverse i u w))
      (abs_nonneg m)).trans
  rw [← mul_assoc, ← mul_assoc]
  calc
    _ ≤ 1/2 * size u z * (2 * size u w) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hm (size_nonneg _ _)) hD (size_nonneg _ _)
        (mul_nonneg (by norm_num) (size_nonneg _ _))
    _ = _ := by ring


end

/-! ## Differentiating the four fluxes -/

abbrev Point := Cartesian.Space 2
abbrev Dir := Column.Dir (Fin 2)

def vec : Dir → Point
  | .t => Cartesian.e none
  | .a => Cartesian.e (some 0)
  | .y i => Cartesian.e (some i.succ)

def line (x : Point) (j : Dir) (s : ℝ) : Point := x + s • vec j

@[simp] theorem line_zero (x : Point) (j : Dir) : line x j 0 = x := by
  simp [line]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Point}

def partialD (j : Dir) (F : Point → E) (x : Point) := sliceDeriv (line x) j F

theorem along_line {F : Point → E} (h : DifferentiableAt ℝ F x) (j : Dir) :
    DifferentiableAt ℝ (fun s => F (line x j s)) 0 := by
  exact DifferentiableAt.comp (f := line x j) (g := F) 0 (by simpa)
    (by unfold line; fun_prop)

theorem partial_eq {F : Point → E} (h : DifferentiableAt ℝ F x) (j : Dir) :
    partialD j F x = fderiv ℝ F x (vec j) := by
  have hl : HasDerivAt (line x j) (vec j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (vec j)).const_add x
  have hh := h.hasFDerivAt
  have hh' : HasFDerivAt F (fderiv ℝ F x) (line x j 0) := by simpa using hh
  exact (hh'.comp_hasDerivAt (0:ℝ) hl).deriv

/-- The fields actually used by the multiplier. The cutoff is a function
of the longitudinal label only. -/
structure Fields where
  U : Point → State
  K : Point → Slope
  Λ : Point → ℝ
  J : Point → ℝ
  σ : Point → ℝ
  cut : ℝ → ℝ
  ν : ℝ

structure Regular (f : Fields) (x : Point) : Prop where
  state : f.U x ∈ Ω
  u : DifferentiableAt ℝ f.U x
  k : DifferentiableAt ℝ f.K x
  speed : DifferentiableAt ℝ f.Λ x
  spacing : DifferentiableAt ℝ f.J x
  drift : DifferentiableAt ℝ f.σ x
  cutoff : DifferentiableAt ℝ f.cut (x (some 0))

namespace Fields

variable (f : Fields)

def M (x : Point) := normal (f.U x) (f.K x) (f.Λ x)
def D (i : Fin 2) (x : Point) := transverse i (f.U x)
def A (x : Point) := metric (f.U x)
def B (x : Point) := (f.A x).comp (f.M x)
def Q (x : Point) := (f.B x).comp (f.M x)
def AD (i : Fin 2) (x : Point) := (f.A x).comp (f.D i x)
def m (x : Point) := f.ν * f.cut (x (some 0))
def test (x : Point) := H (f.U x) (f.K x) (f.Λ x) (f.m x)
def mass (x : Point) := f.A x - f.m x • f.B x

/-- The transverse flux uses A Dᵢ, without the multiplier. -/
def flux : Dir → Point → Form State
  | .t, x => f.J x • f.mass x
  | .a, x => (f.J x * f.σ x) • f.mass x + (f.B x - f.m x • f.Q x)
  | .y i, x => f.J x • f.AD i x

def quadratic (Z : Point → State) (j : Dir) (x : Point) :=
  f.flux j x (Z x) (Z x)

def divergence (Z : Point → State) (x : Point) :=
  partialD .t (f.quadratic Z .t) x + partialD .a (f.quadratic Z .a) x +
    ∑ i, partialD (.y i) (f.quadratic Z (.y i)) x

def production (x : Point) :=
  partialD .t (f.flux .t) x + partialD .a (f.flux .a) x +
    ∑ i, partialD (.y i) (f.flux (.y i)) x

def JL (Z : Point → State) (x : Point) :=
  f.M x (partialD .a Z x) + f.J x • (partialD .t Z x + f.σ x • partialD .a Z x +
    ∑ i, f.D i x (partialD (.y i) Z x))

def cross (Z : Point → State) (x : Point) :=
  2 * f.J x * ∑ i, f.A x (Z x - f.test x (Z x)) (f.D i x (partialD (.y i) Z x))

theorem JL_eq (Z : Point → State) (x : Point) (c : Column.Coeff (Fin 2) State)
    (hm : c.M = f.M x) (hj : c.J = f.J x) (hs : c.σ = f.σ x)
    (hd : ∀ i, c.D i = f.D i x) :
    f.JL Z x = c.JL (fun j => partialD j Z x) := by
  simp only [JL, Column.Coeff.JL, Column.Coeff.along, hm, hj, hs, hd]

theorem mass_apply (x : Point) (z w : State) :
    f.mass x z w = f.A x (f.test x z) w := by
  simp only [mass, B, test, H_apply, M, ContinuousLinearMap.comp_apply, map_sub, map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]

theorem flux_t (x : Point) (z w : State) :
    f.flux .t x z w = f.J x * f.A x (f.test x z) w := by
  simp only [flux, ContinuousLinearMap.smul_apply, smul_eq_mul, mass_apply]

theorem flux_a (hu : f.U x ∈ Ω) (z w : State) :
    f.flux .a x z w = f.J x * f.σ x * f.A x (f.test x z) w +
      f.A x (f.test x z) (f.M x w) := by
  simp only [flux, ContinuousLinearMap.smul_apply, smul_eq_mul, mass_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, Q, B, A,
    test, H_apply, map_sub, map_smul, M, ContinuousLinearMap.comp_apply, normal_adj hu]

theorem flux_y (hu : f.U x ∈ Ω) (i : Fin 2) (z w : State) :
    f.flux (.y i) x z w = f.J x * f.A x z (f.D i x w) := by
  simp only [flux, ContinuousLinearMap.smul_apply, smul_eq_mul, AD,
    ContinuousLinearMap.comp_apply, A, D, transverse, symbol_adj _ hu]

theorem square (hu : f.U x ∈ Ω) (z w : State) :
    f.Q x z w = f.A x (f.M x z) (f.M x w) := normal_adj hu _ _

theorem symmetric (hu : f.U x ∈ Ω) (j : Dir) (z w : State) :
    f.flux j x z w = f.flux j x w z := by
  have ht : f.A x (f.test x z) w = f.A x (f.test x w) z :=
    (H_adj hu _ _).trans (metric_comm _ _ _)
  cases j with
  | t => rw [flux_t, flux_t, ht]
  | a =>
    have hn : f.B x z w = f.B x w z := (normal_adj hu _ _).trans (metric_comm _ _ _)
    have hq : f.Q x z w = f.Q x w z := by
      rw [square f hu, square f hu]; exact metric_comm _ _ _
    simp only [flux, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, mass_apply, ht, hn, hq]
  | y i =>
    rw [flux_y f hu, flux_y f hu]
    exact congrArg (_ * ·) ((metric_comm _ _ _).trans (symbol_adj i.succ hu _ _))

end Fields


variable {f : Fields} {Z : Point → State}

namespace Regular

theorem A (h : Regular f x) : DifferentiableAt ℝ f.A x :=
  ((metric_smooth h.state).differentiableAt (by simp)).comp x h.u

theorem M (h : Regular f x) : DifferentiableAt ℝ f.M x :=
  (((pencil_smooth _ h.state (f.K x)).differentiableAt (by simp)).comp
    (g := Branch.pencil longitudinal transverse) (f := fun y => (f.U y, f.K y)) x
    (h.u.prodMk h.k)).sub (h.speed.smul (differentiableAt_const (ContinuousLinearMap.id ℝ State)))

theorem B (h : Regular f x) : DifferentiableAt ℝ f.B x := h.A.clm_comp h.M

theorem Q (h : Regular f x) : DifferentiableAt ℝ f.Q x := h.B.clm_comp h.M

theorem AD (h : Regular f x) (i : Fin 2) : DifferentiableAt ℝ (f.AD i) x :=
  h.A.clm_comp (((symbol_smooth i.succ h.state).differentiableAt (by simp)).comp x h.u)

theorem m (h : Regular f x) : DifferentiableAt ℝ f.m x :=
  (differentiableAt_const f.ν).mul (h.cutoff.comp (f := Cartesian.longitudinal 2) x
    (Cartesian.longitudinal 2).differentiableAt)

theorem mass (h : Regular f x) : DifferentiableAt ℝ f.mass x :=
  h.A.sub (f := f.A) (h.m.smul (f := f.B) h.B)

theorem flux (h : Regular f x) (j : Dir) : DifferentiableAt ℝ (f.flux j) x := by
  cases j with
  | t => exact h.spacing.smul (f := f.mass) h.mass
  | a =>
    exact ((h.spacing.mul h.drift).smul (f := f.mass) h.mass).add
      (h.B.sub (f := f.B) (h.m.smul (f := f.Q) h.Q))
  | y i => exact h.spacing.smul (f := f.AD i) (h.AD i)

theorem flux_rule (h : Regular f x) (hz : DifferentiableAt ℝ Z x) (j : Dir) :
    partialD j (f.quadratic Z j) x =
      2 * f.flux j x (Z x) (partialD j Z x) + partialD j (f.flux j) x (Z x) (Z x) :=
  LocalEnergy.slice_rule x (line x) j Z (f.flux j) (line_zero _ _)
    (along_line hz _) (along_line (E := Form State) (F := f.flux j) (h.flux j) j) (f.symmetric h.state j)

/-- The derivative of the moving metric is part of `production`. The
transverse error is retained because H and Dᵢ need not commute. -/
theorem local_energy (h : Regular f x) (hz : DifferentiableAt ℝ Z x) :
    f.divergence Z x = 2 * f.A x (f.test x (Z x)) (f.JL Z x) +
      f.cross Z x + f.production x (Z x) (Z x) := by
  simp only [Fields.divergence, h.flux_rule hz, Fields.flux_t,
    f.flux_a h.state, f.flux_y h.state,
    Fields.JL, Fields.cross, Fields.production, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    map_sub, map_add, map_smul, smul_eq_mul, map_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem transverse_cost (h : Regular f x) (hj : 0 ≤ f.J x)
    (ha : ∀ j, axis (f.U x) j ≤ 2)
    (hm : |f.m x| * bound (f.U x) (f.K x) (f.Λ x) ≤ 1/2)
    (Z : Point → State) :
    |f.cross Z x| ≤ 2 * f.J x * size (f.U x) (Z x) *
      ∑ i, size (f.U x) (partialD (.y i) Z x) := by
  have hJ : 0 ≤ 2 * f.J x := by positivity
  rw [Fields.cross, abs_mul, abs_of_nonneg hJ, mul_assoc (2 * f.J x), Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hJ
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => cross_bound h.state hm ha i _ _

theorem time_energy (h : Regular f x) (hj : 0 ≤ f.J x)
    (hm : |f.m x| * bound (f.U x) (f.K x) (f.Λ x) ≤ 1/2) (z : State) :
    f.J x * (1/2 * f.A x z z) ≤ f.flux .t x z z ∧
    f.flux .t x z z ≤ f.J x * (3/2 * f.A x z z) := by
  rw [Fields.flux_t, Fields.A, metric_comm _ (f.test x z) z]
  have hc := coercive h.state hm z
  exact ⟨mul_le_mul_of_nonneg_left hc.1 hj, mul_le_mul_of_nonneg_left hc.2 hj⟩

end Regular


/-! ## Isolating the negative normal square -/

private def plane (x : Point) (s b : ℝ) := line (line x .t s) .a b

private lemma time_slice {F : Point → E} (h : DifferentiableAt ℝ F x) :
    HasDerivAt (fun s => F (plane x s 0)) (partialD .t F x) 0 := by
  simp only [plane, line_zero]
  exact (along_line h .t).hasDerivAt

private lemma normal_slice {F : Point → E} (h : DifferentiableAt ℝ F x) :
    HasDerivAt (fun b => F (plane x 0 b)) (partialD .a F x) 0 := by
  simp only [plane, line_zero]
  exact (along_line h .a).hasDerivAt

private lemma time_label (x : Point) (s : ℝ) : line x .t s (some 0) = x (some 0) := by
  simp [line, vec, Cartesian.e]

private lemma normal_label (x : Point) (b : ℝ) :
    line x .a b (some 0) = x (some 0) + b := by
  simp [line, vec, Cartesian.e]

namespace Fields

variable (f : Fields)

def m' (x : Point) := f.ν * deriv f.cut (x (some 0))

def driftJ (x : Point) := partialD .t f.J x + f.σ x * partialD .a f.J x

def normalError (x : Point) :=
  Multiplier.remainder (f.J x) (partialD .t f.J x) (partialD .a f.J x)
    (f.σ x) (partialD .a f.σ x) (f.m x) (f.m' x)
    (f.A x) (f.B x) (partialD .t f.A x) (partialD .a f.A x)
    (partialD .t f.B x) (partialD .a f.B x) (partialD .a f.Q x)

def remainder (x : Point) :=
  f.normalError x + ∑ i, partialD (.y i) (f.flux (.y i)) x

end Fields


namespace Regular

theorem normal_production (h : Regular f x) :
    partialD .t (f.flux .t) x + partialD .a (f.flux .a) x =
      f.driftJ x • f.A x + partialD .a f.B x - f.m' x • f.Q x + f.normalError x := by
  have hc : HasDerivAt (fun b => f.cut (x (some 0) + b)) (deriv f.cut (x (some 0))) 0 := by
    simpa using h.cutoff.hasDerivAt.comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add (x (some 0))) (by simp)
  have hm := Multiplier.matrix (E := Form State) (t := 0) (a := 0) f.ν
    (J := fun s b => f.J (plane x s b)) (σ := fun s b => f.σ (plane x s b))
    (A := fun s b => f.A (plane x s b)) (B := fun s b => f.B (plane x s b))
    (Q := fun s b => f.Q (plane x s b))
    (time_slice h.spacing) (normal_slice h.spacing) (normal_slice h.drift) hc
    (time_slice (F := f.A) h.A) (normal_slice (F := f.A) h.A)
    (time_slice (F := f.B) h.B) (normal_slice (F := f.B) h.B)
    (normal_slice (F := f.Q) h.Q)
  simpa only [partialD, sliceDeriv, Fields.flux, Fields.mass, Fields.normalError,
    Fields.driftJ, Fields.m, Fields.m', plane, line_zero, time_label, normal_label, add_zero]
    using hm

theorem production (h : Regular f x) :
    f.production x = f.driftJ x • f.A x + partialD .a f.B x - f.m' x • f.Q x +
      f.remainder x := by
  rw [Fields.production, h.normal_production, add_assoc, Fields.remainder]

theorem production_apply (h : Regular f x) (z : State) :
    f.production x z z = f.driftJ x * f.A x z z + partialD .a f.B x z z -
      f.m' x * f.A x (f.M x z) (f.M x z) + f.remainder x z z := by
  rw [h.production]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, f.square h.state]

/-- With a nondecreasing cutoff the normal square has the favorable sign.
All other terms in this identity remain defined when J vanishes. -/
theorem energy_with_square (h : Regular f x) (hz : DifferentiableAt ℝ Z x) :
    f.divergence Z x + f.m' x * f.A x (f.M x (Z x)) (f.M x (Z x)) =
      2 * f.A x (f.test x (Z x)) (f.JL Z x) + f.cross Z x +
      f.driftJ x * f.A x (Z x) (Z x) + partialD .a f.B x (Z x) (Z x) +
      f.remainder x (Z x) (Z x) := by
  rw [h.local_energy hz, h.production_apply]
  ring

theorem normal_nonneg (h : Regular f x) (hν : 0 ≤ f.ν)
    (hc : 0 ≤ deriv f.cut (x (some 0))) (z : State) :
    0 ≤ f.m' x * f.A x (f.M x z) (f.M x z) :=
  mul_nonneg (mul_nonneg hν hc) (ConeSpeed.metric_nonneg h.state _)

end Regular


/-! ## A quantitative bound for the full remainder -/

/-- Only the transverse derivative of J is charged to √J. The
derivatives of the cutoff do not enter the constant L. -/
structure CoefficientBounds (f : Fields) (x : Point) (L : ℝ) : Prop where
  large : 1 ≤ L
  Jt : |partialD .t f.J x| ≤ L
  Ja : |partialD .a f.J x| ≤ L
  drift : |f.σ x| ≤ L
  drift_a : |partialD .a f.σ x| ≤ L
  A : ‖f.A x‖ ≤ L
  B : ‖f.B x‖ ≤ L
  At : ‖partialD .t f.A x‖ ≤ L
  Aa : ‖partialD .a f.A x‖ ≤ L
  Bt : ‖partialD .t f.B x‖ ≤ L
  Ba : ‖partialD .a f.B x‖ ≤ L
  Qa : ‖partialD .a f.Q x‖ ≤ L
  AD : ∀ i, ‖f.AD i x‖ ≤ L
  ADy : ∀ i, ‖partialD (.y i) (f.AD i) x‖ ≤ L
  Jy : ∀ i, |partialD (.y i) f.J x| ≤ L * Real.sqrt (f.J x)

variable {L δ : ℝ}

namespace Regular

theorem transverse_product (h : Regular f x) (i : Fin 2) :
    partialD (.y i) (f.flux (.y i)) x =
      f.J x • partialD (.y i) (f.AD i) x + partialD (.y i) f.J x • f.AD i x := by
  have hj := (along_line h.spacing (.y i)).hasDerivAt
  have hd := (along_line (E := Form State) (F := f.AD i) (h.AD i) (.y i)).hasDerivAt
  simpa only [partialD, sliceDeriv, Fields.flux, line_zero] using
    (hj.smul (F := Form State) hd).deriv

theorem transverse_remainder (h : Regular f x) (hj : 0 ≤ f.J x)
    (hb : CoefficientBounds f x L) :
    ‖∑ i, partialD (.y i) (f.flux (.y i)) x‖ ≤
      2 * L * f.J x + 2 * L^2 * Real.sqrt (f.J x) := by
  calc
    _ ≤ ∑ _i : Fin 2, (f.J x * L + L * Real.sqrt (f.J x) * L) := by
      refine (norm_sum_le Finset.univ
        (fun i => partialD (.y i) (f.flux (.y i)) x)).trans ?_
      refine Finset.sum_le_sum fun i _ => ?_
      rw [h.transverse_product i]
      exact Multiplier.bound_add (E := Form State)
        (Multiplier.bound_smul (E := Form State) (abs_of_nonneg hj).le (hb.ADy i))
        (Multiplier.bound_smul (E := Form State) (hb.Jy i) (hb.AD i))
    _ = _ := by rw [Fin.sum_univ_two]; ring

/-- The square-root contribution comes entirely from the transverse
flux. In the normal error the loss of ν is accompanied by J. -/
theorem remainder_bound (h : Regular f x) (hj : 0 ≤ f.J x)
    (hb : CoefficientBounds f x L) (hν : 0 ≤ f.ν) (hδ : 0 ≤ δ)
    (hs : 2 * f.ν * δ ≤ 1) (hc : |f.cut (x (some 0))| ≤ 2 * δ)
    (hc' : |deriv f.cut (x (some 0))| ≤ 1) :
    ‖f.remainder x‖ ≤
      6 * L^3 * f.ν * δ + 8 * L^3 * (1 + f.ν) * f.J x +
      2 * L^2 * Real.sqrt (f.J x) := by
  have hn : ‖f.normalError x‖ ≤ 6 * L^3 * f.ν * δ + 6 * L^3 * (1 + f.ν) * f.J x :=
    Multiplier.remainder_bound (E := Form State) hj hν hδ hs hc hc' hb.large
      hb.Jt hb.Ja hb.drift hb.drift_a hb.A hb.B hb.At hb.Aa hb.Bt hb.Ba hb.Qa
  have hl₀ := zero_le_one.trans hb.large
  have hl : L ≤ L^3 * (1 + f.ν) := by
    have h₂ := mul_le_mul_of_nonneg_right hb.large hl₀
    have h₃ := mul_le_mul_of_nonneg_right h₂ hl₀
    linarith only [h₂, h₃, mul_nonneg (pow_nonneg hl₀ 3) hν]
  refine (Multiplier.bound_add (E := Form State) hn (h.transverse_remainder hj hb)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hl hj]

end Regular


end MHDFourCusp.MHD.PressureEnergy
end

