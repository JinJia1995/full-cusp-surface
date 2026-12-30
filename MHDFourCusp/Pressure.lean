import MHDFourCusp.PlaneEquations
import MHDFourCusp.InitialTest
import Mathlib.Tactic.Module

/-!
# The pressure coordinate for a plane solution with other families present

The selected physical column has pressure component γp. This makes a
single signed pressure functional sufficient along the whole incoming
strip. The projection below eliminates the large derivative exactly.
No inverse spacing occurs in the formula on the right of ip:V.
-/
set_option autoImplicit false
namespace MHDFourCusp.MHD.Pressure
open Interaction PlaneEquations
open scoped ContDiff
noncomputable section

def slope (i : Family) := deriv (projected i) (firstLabel i)
def row (d : ℝ) : Row := d⁻¹ • coord p
def normalized (i : Family) (u : State) (ℓ : Row) := (ℓ (column i u))⁻¹ • column i u
def project (ℓ : Row) (r : State) : State →L[ℝ] State :=
  ContinuousLinearMap.id ℝ State - ℓ.smulRight r

theorem slope_compression (i : Family) : genuine i rest * slope i = -i.k :=
  (compression_minimum i).1

theorem slope_ne (i : Family) : slope i ≠ 0 := by
  intro h
  have he := slope_compression i
  rw [h,mul_zero] at he
  exact i.k_pos.ne' (neg_eq_zero.mp he.symm)

theorem row_column (i : Family) (u : State) (d : ℝ) :
    row d (column i u) = d⁻¹ * (gamma * u p) := rfl

theorem row_ne (i : Family) {u : State} (hu : u ∈ Ω) {d : ℝ} (hd : d ≠ 0) :
    row d (column i u) ≠ 0 :=
  mul_ne_zero (inv_ne_zero hd) (mul_pos gamma_pos hu).ne'

theorem scale (i : Family) : row (slope i) (slope i • column i rest) = 1 := by
  rw [map_smul,smul_eq_mul,row_column,rest_p]
  simp [gamma, slope_ne i]

theorem normalized_rest (i : Family) :
    normalized i rest (row (slope i)) = slope i • column i rest := by
  simp [normalized,row_column,gamma]

theorem scaled_rate (i : Family) (ε : ℝ) :
    fderiv ℝ (eigenvalue i) rest (normalized i rest (row (ε * slope i))) = -ε*i.k := by
  have hr : normalized i rest (row (ε * slope i)) = (ε * slope i) • column i rest := by
    simp [normalized,row_column,gamma]
  rw [hr,map_smul,smul_eq_mul]
  change ε * slope i * genuine i rest = _
  linarith only [congrArg (ε * ·) (slope_compression i)]

theorem project_apply (ℓ : Row) (r z : State) : project ℓ r z = z - ℓ z • r := rfl
variable {i : Family} {u : State} {ℓ : Row}

theorem unit (hn : ℓ (column i u) ≠ 0) : ℓ (normalized i u ℓ) = 1 := by
  simp [normalized,hn]

theorem kill (hn : ℓ (column i u) ≠ 0) :
    project ℓ (normalized i u ℓ) (column i u) = 0 := by
  rw [project_apply, normalized, smul_inv_smul₀ hn, sub_self]

theorem perpendicular (hn : ℓ (column i u) ≠ 0) (z : State) :
    ℓ (project ℓ (normalized i u ℓ) z) = 0 := by
  rw [project_apply,map_sub,map_smul,unit hn,smul_eq_mul,mul_one,sub_self]

theorem normalized_smooth (hu : u ∈ oblique) (hn : ℓ (column i u) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => normalized i z ℓ) u := by
  have hr := column_smooth i hu
  exact ((ℓ.contDiff.contDiffAt.comp u hr).inv hn).smul hr

/-- The identity remains meaningful even when J = 0. -/
theorem split (hn : ℓ (column i u) ≠ 0) {v S : State} {J w : ℝ}
    (h : v = w • column i u + J • S) :
    v = ℓ v • normalized i u ℓ + J • project ℓ (normalized i u ℓ) S := by
  have h₁ := congrArg (project ℓ (normalized i u ℓ)) h
  rw [map_add,map_smul,map_smul,kill hn,smul_zero,zero_add,project_apply] at h₁
  exact (sub_eq_iff_eq_add'.mp h₁)

theorem divide (hn : ℓ (column i u) ≠ 0) {v S : State} {J w : ℝ}
    (h : v = w • column i u + J • S) (hμ : ℓ v ≠ 0) :
    (ℓ v)⁻¹ • v - normalized i u ℓ =
      (J / ℓ v) • project ℓ (normalized i u ℓ) S := by
  have he := congrArg (fun z : State => (ℓ v)⁻¹ • z) (split hn h)
  simp only [smul_add,inv_smul_smul₀ hμ,smul_smul,← div_eq_inv_mul] at he
  exact sub_eq_iff_eq_add'.mpr he

def weakState (i : Family) (U : Field) (X : Scalar) (q : Point) :=
  ∑ j, weak i U X j q • column j (pulled U X q)

def residual (i : Family) (U : Field) (X : Scalar) (ℓ : Row) (q : Point) :=
  project ℓ (normalized i (pulled U X q) ℓ) (weakState i U X q)

variable {b : ℝ} {U : Field} {X : Scalar} {q : Point}

theorem plane_split (h : CharacteristicAt i U X q) (hu : SolutionAt b U (graph X q))
    (hn : ℓ (column i (pulled U X q)) ≠ 0) :
    let v := fderiv ℝ (pulled U X) q (0,1)
    v = ℓ v • normalized i (pulled U X q) ℓ + spacing X q • residual i U X ℓ q :=
  split hn (h.state hu).2

theorem quotient (h : CharacteristicAt i U X q) (hu : SolutionAt b U (graph X q))
    (hn : ℓ (column i (pulled U X q)) ≠ 0)
    (hμ : ℓ (fderiv ℝ (pulled U X) q (0,1)) ≠ 0) (hj : spacing X q ≠ 0) :
    let v := fderiv ℝ (pulled U X) q (0,1)
    (spacing X q / ℓ v)⁻¹ • ((ℓ v)⁻¹ • v - normalized i (pulled U X q) ℓ) =
      residual i U X ℓ q := by
  dsimp only
  rw [divide hn (h.state hu).2 hμ,inv_smul_smul₀ (div_ne_zero hj hμ)]
  rfl

def transport (i : Family) (u : State) : State →L[ℝ] State :=
  eigenvalue i u • ContinuousLinearMap.id ℝ State - longitudinal u

theorem transport_column (i j : Family) (hu : u ∈ oblique) :
    transport i u (column j u) = (eigenvalue i u - eigenvalue j u) • column j u := by
  simp only [transport,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,column_eigen j hu,sub_smul]

theorem transport_project (hu : u ∈ oblique) (ℓ : Row) (z : State) :
    transport i u (project ℓ (normalized i u ℓ) z) = transport i u z := by
  rw [project_apply,normalized,map_sub,map_smul,map_smul,transport_column _ _ hu,
    sub_self,zero_smul,smul_zero,smul_zero,sub_zero]

theorem plane_time (h : CharacteristicAt i U X q) (hu : SolutionAt b U (graph X q))
    (ℓ : Row) : fderiv ℝ (pulled U X) q (1,0) =
      transport i (pulled U X q) (residual i U X ℓ q) := by
  have ho : pulled U X q ∈ oblique := hu.admissible
  rw [(h.state hu).1,residual,transport_project ho,weakState,map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_smul,transport_column _ _ ho,smul_smul,mul_comm]

/-- Smooth dependence of the expression for the quotient on the
incoming state and the four weak components. -/
def regular (i : Family) (ℓ : Row) (z : State × (Family → ℝ)) :=
  project ℓ (normalized i z.1 ℓ) (∑ j, z.2 j • column j z.1)

theorem regular_smooth {z : State × (Family → ℝ)} (hu : z.1 ∈ oblique)
    (hn : ℓ (column i z.1) ≠ 0) : ContDiffAt ℝ ∞ (regular i ℓ) z := by
  let S : State × (Family → ℝ) → State := fun z => ∑ j, z.2 j • column j z.1
  have hs : ContDiffAt ℝ ∞ S z := by
    apply ContDiffAt.sum
    intro j _
    exact ((contDiff_apply ℝ ℝ j).contDiffAt.comp z contDiffAt_snd).smul
      ((column_smooth j hu).comp z contDiffAt_fst)
  exact hs.sub ((ℓ.contDiff.contDiffAt.comp z hs).smul
    ((normalized_smooth hu hn).comp z contDiffAt_fst))

theorem residual_eq (i : Family) (ℓ : Row) (U : Field) (X : Scalar) (q : Point) :
    residual i U X ℓ q = regular i ℓ (pulled U X q,fun j => weak i U X j q) := rfl

end
end MHDFourCusp.MHD.Pressure
