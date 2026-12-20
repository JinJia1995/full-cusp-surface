import Column
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The highest-order transverse column

The raw rows and the two relations for the polarization suffice for the
frozen equation. Along coordinate curves we then differentiate the actual
column. The final equation uses a coefficient with no inverse powers of J.
-/

namespace Cusp.Corrected
open Cusp.Column Cusp.Column.Dir

noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The column Bᵢ* in Section 5. -/
def B (c : Coeff ι E) (u : Data ι E) (i : ι) := c.Y u i - (u.k i / c.J) • c.R

theorem B_eq (c : Coeff ι E) (u : Data ι E) (i : ι) :
    B c u i = u.w i - u.k i • (c.V + c.J⁻¹ • c.R) := by
  rw [B, Coeff.Y, smul_add, smul_smul, div_eq_mul_inv]
  abel

theorem recover_ratio (c : Coeff ι E) (u : Data ι E) (i : ι)
    (hℓ : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0) (hw : c.ℓ (u.w i) = 0) :
    u.k i / c.J = -c.ℓ (B c u i) := by
  simp [B, Coeff.Y, map_smul, hℓ, hV, hw]

theorem recover_k (c : Coeff ι E) (u : Data ι E) (i : ι)
    (hJ : 0 < c.J) (hℓ : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0) (hw : c.ℓ (u.w i) = 0) :
    u.k i = c.J * (-c.ℓ (B c u i)) := by
  rw [← recover_ratio c u i hℓ hV hw, mul_div_cancel₀ _ hJ.ne']

variable [Fintype ι]

theorem JL_sub (c : Coeff ι E) (f g : Dir ι → E) :
    c.JL (fun ν => f ν - g ν) = c.JL f - c.JL g := by
  simp only [Coeff.JL, Coeff.along, map_sub, smul_sub, smul_add, Finset.sum_sub_distrib]
  abel

theorem JL_smul (c : Coeff ι E) (r : ℝ) (f : Dir ι → E) :
    c.JL (fun ν => r • f ν) = r • c.JL f := by
  simp only [Coeff.JL, Coeff.along, map_smul, smul_add, Finset.smul_sum,
    smul_comm c.σ r, smul_comm c.J r]

/-- Tangential part, with the physical transverse matrices. -/
def tangential (c : Coeff ι E) (f : Dir ι → E) :=
  c.along f + ∑ i, c.D i (f (y i))

theorem JL_eq (c : Coeff ι E) (f : Dir ι → E) :
    c.JL f = c.M (f a) + c.J • tangential c f := rfl

theorem JL_scalar_R (c : Coeff ι E) (f : Dir ι → ℝ) :
    c.JL (fun ν => f ν • c.R) =
      f a • c.M c.R + c.J • (c.along f • c.R + ∑ j, f (y j) • c.D j c.R) := by
  simp only [Coeff.JL, Coeff.along, map_smul, add_smul, smul_smul, smul_eq_mul]

variable {c : Coeff ι E} {x : Dir ι → Data ι E} {e : Errors ι E}

/-- The mixed derivatives of w and k allow the transverse sum in JℒYᵢ
to be read from the i-th transverse derivative of Z. -/
theorem frozen_Y (h : Raw c x e) (i : ι) :
    c.JL (fun ν => c.Y (x ν) i) =
      c.J • c.ehat e i - (c.J * c.s (x (y i))) • c.R +
        c.M (e.compat i + ∑ j, (x (y i)).k j • c.Ri j) := by
  have hg : c.D₀ (fun ν => c.Y (x ν) i) + (∑ j, c.C j (c.Y (x (y j)) i)) =
      c.ehat e i - c.s (x (y i)) • c.R - c.M (x (y i)).v := by
    rw [← h.red2 i, Coeff.Z]
    rw [show (∑ j, c.C j (c.Y (x (y j)) i)) = ∑ j, c.C j (c.Y (x (y i)) j) from
      Finset.sum_congr rfl fun j _ => congrArg (c.C j) (h.mixY i j)]
    abel
  rw [Coeff.JL, ← c.D₀_C (fun ν => c.Y (x ν) i), hg, h.red3]
  simp only [map_add, map_smul, smul_sub, smul_smul]
  abel

/-- The part subtracted from Y has the same slope derivatives. Its
normal derivative of k disappears because M R = 0. -/
theorem frozen_slope (h : Raw c x e) (hJ : 0 < c.J) (hR : c.M c.R = 0) (i : ι) :
    c.JL (fun ν => ((x ν).k i / c.J) • c.R) =
      (e.k i - c.J * c.s (x (y i))) • c.R + ∑ j, (x (y j)).k i • c.C j c.R := by
  have hs : (fun ν => ((x ν).k i / c.J) • c.R) =
      (fun ν => c.J⁻¹ • (x ν).k i • c.R) := by
    funext ν
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  rw [hs, JL_smul c c.J⁻¹ (fun ν => (x ν).k i • c.R), Coeff.JL,
    ← c.D₀_C (fun ν => (x ν).k i • c.R), c.D₀_smul (fun ν => (x ν).k i) c.R,
    map_smul, hR, smul_zero, zero_add, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul,
    eq_sub_of_add_eq (h.k i)]
  simp only [map_smul]

theorem frozen_B (h : Raw c x e) (hJ : 0 < c.J) (hR : c.M c.R = 0)
    (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) (i : ι) :
    c.JL (fun ν => B c (x ν) i) =
      c.J • c.ehat e i + c.M (e.compat i) - e.k i • c.R := by
  unfold B
  rw [JL_sub c (fun ν => c.Y (x ν) i) (fun ν => ((x ν).k i / c.J) • c.R),
    frozen_Y h i, frozen_slope h hJ hR i]
  exact Cusp.Flux.frozen_corrected c.M.toLinearMap Finset.univ
    (fun j => (c.C j).toLinearMap) c.R c.Ri hRi c.J (c.s (x (y i))) (e.k i)
    (fun l j => (x (y l)).k j) h.mixK i (c.ehat e i) (e.compat i)


/-! ## The quotient in the differentiated coefficient -/

/-- Directional derivative of the quotient R/J. -/
def dquot (c : Coeff ι E) (dR : E) (dJ : ℝ) :=
  c.J⁻¹ • dR - (c.J ^ 2)⁻¹ • dJ • c.R

/-- Numerator of the simple pole, including the derivatives of J. -/
def numerator (c : Coeff ι E) (dR : Dir ι → E) (dJ : Dir ι → ℝ) :=
  c.M (dR a) - c.along dJ • c.R - ∑ j, dJ (y j) • c.D j c.R

/-- The full coefficient of rᵢ in Section 9, including its value at J = 0. -/
def bracket (c : Coeff ι E) (dV dR : Dir ι → E) (dJ : Dir ι → ℝ) :=
  c.J • c.JL dV + c.J • tangential c dR + numerator c dR dJ

theorem bracket_zero (hJ : c.J = 0) (dV dR : Dir ι → E) (dJ : Dir ι → ℝ) :
    bracket c dV dR dJ = numerator c dR dJ := by
  rw [bracket, hJ, zero_smul, zero_smul, zero_add, zero_add]

/-- The quotient rule before using the eigenvector identity. -/
theorem singular (hJ : 0 < c.J) (dR : Dir ι → E) (dJ : Dir ι → ℝ) :
    c.JL (fun ν => dquot c (dR ν) (dJ ν)) =
      tangential c dR + c.J⁻¹ • numerator c dR dJ -
        (dJ a / c.J ^ 2) • c.M c.R := by
  have h₁ (v : E) : c.J⁻¹ • c.J • v = v := by
    rw [smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
  have h₂ (v : E) : (c.J ^ 2)⁻¹ • c.J • v = c.J⁻¹ • v := by
    rw [smul_smul, ← inv_pow, pow_two, mul_assoc, inv_mul_cancel₀ hJ.ne', mul_one]
  have h₃ (v : E) : (c.J ^ 2)⁻¹ • dJ a • v = (dJ a / c.J ^ 2) • v := by
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  unfold dquot
  rw [JL_sub c (fun ν => c.J⁻¹ • dR ν) (fun ν => (c.J ^ 2)⁻¹ • dJ ν • c.R),
    JL_smul c c.J⁻¹ dR, JL_smul c (c.J ^ 2)⁻¹ (fun ν => dJ ν • c.R),
    JL_eq c dR, JL_scalar_R, smul_add, h₁, smul_add, h₂, h₃]
  simp only [numerator, smul_sub, smul_add]
  abel

theorem single_pole (hJ : 0 < c.J) (hR : c.M c.R = 0)
    (dR : Dir ι → E) (dJ : Dir ι → ℝ) :
    c.JL (fun ν => dquot c (dR ν) (dJ ν)) =
      tangential c dR + c.J⁻¹ • numerator c dR dJ := by
  rw [singular hJ, hR, smul_zero, sub_zero]

/-- Substituting k = Jr eliminates the remaining denominator. -/
theorem regular_product (hJ : 0 < c.J) (hR : c.M c.R = 0)
    (dV dR : Dir ι → E) (dJ : Dir ι → ℝ) (k r : ℝ) (hk : k = c.J * r) :
    k • c.JL (fun ν => dV ν + dquot c (dR ν) (dJ ν)) = r • bracket c dV dR dJ := by
  rw [c.JL_add dV (fun ν => dquot c (dR ν) (dJ ν)), single_pole hJ hR,
    hk, mul_comm c.J r, mul_smul, smul_add c.J, smul_add c.J, smul_smul,
    mul_inv_cancel₀ hJ.ne', one_smul, bracket, add_assoc]

/-! ## Actual derivatives along the coordinate curves of Section 5 -/

def quotient (b : Curve ι E) (s : ℝ) :=
  (b.coeff s).J⁻¹ • (b.coeff s).R

def speed (b : Curve ι E) (s : ℝ) := (b.coeff s).V + quotient b s

def Bcurve (b : Curve ι E) (i : ι) (s : ℝ) := B (b.coeff s) (b.data s) i

section Derivatives

omit [Fintype ι]

variable {b : Curve ι E} {u du : Data ι E} {δ : Change ι E} {dR : E} {dJ : ℝ}

theorem hasDerivAt_quotient (hJ : 0 < c.J) (hc : b.coeff 0 = c)
    (hR' : HasDerivAt (fun s => (b.coeff s).R) dR 0)
    (hJ' : HasDerivAt (fun s => (b.coeff s).J) dJ 0) :
    HasDerivAt (quotient b) (dquot c dR dJ) 0 := by
  have hne : (b.coeff 0).J ≠ 0 := by rw [hc]; exact hJ.ne'
  have hd := (hJ'.inv hne).smul hR'
  rw [hc, neg_div, neg_smul, ← sub_eq_add_neg, div_eq_mul_inv, mul_comm dJ, mul_smul] at hd
  exact hd

theorem hasDerivAt_speed (hJ : 0 < c.J) (hb : b.Realizes c u du δ)
    (hR' : HasDerivAt (fun s => (b.coeff s).R) dR 0)
    (hJ' : HasDerivAt (fun s => (b.coeff s).J) dJ 0) :
    HasDerivAt (speed b) (δ.V + dquot c dR dJ) 0 :=
  hb.dV.add (hasDerivAt_quotient hJ hb.coeff hR' hJ')

theorem hasDerivAt_B (hJ : 0 < c.J) (hb : b.Realizes c u du δ)
    (hR' : HasDerivAt (fun s => (b.coeff s).R) dR 0)
    (hJ' : HasDerivAt (fun s => (b.coeff s).J) dJ 0) (i : ι) :
    HasDerivAt (Bcurve b i) (B c du i - u.k i • deriv (speed b) 0) 0 := by
  have hs := hasDerivAt_speed hJ hb hR' hJ'
  have hd := (hb.dw i).sub ((hb.dk i).smul hs)
  have h₀ : speed b 0 = c.V + c.J⁻¹ • c.R := by rw [speed, quotient, hb.coeff]
  rw [hb.data, h₀, add_comm (u.k i • _), ← sub_sub] at hd
  rw [show Bcurve b i = (fun s => (b.data s).w i - (b.data s).k i • speed b s) from
    funext fun s => B_eq (b.coeff s) (b.data s) i, hs.deriv, B_eq]
  exact hd

end Derivatives


/-- Equation (B) with all derivatives restored. The highest-order error
e.compat and the slope source e.k occur without a power of J. -/
theorem equation (h : Raw c x e) (hJ : 0 < c.J) (hR : c.M c.R = 0)
    (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) (u : Data ι E)
    (δ : Dir ι → Change ι E) (b : Dir ι → Curve ι E)
    (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν))
    (dR : Dir ι → E) (dJ : Dir ι → ℝ)
    (hR' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).R) (dR ν) 0)
    (hJ' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).J) (dJ ν) 0) (i : ι) :
    c.JL (fun ν => deriv (Bcurve (b ν) i) 0) =
      c.J • c.ehat e i + c.M (e.compat i) - e.k i • c.R -
        u.k i • c.JL (fun ν => deriv (speed (b ν)) 0) := by
  simp only [fun ν => (hasDerivAt_B hJ (hb ν) (hR' ν) (hJ' ν) i).deriv]
  rw [JL_sub c (fun ν => B c (x ν) i) (fun ν => u.k i • deriv (speed (b ν)) 0),
    frozen_B h hJ hR hRi i, JL_smul c (u.k i) (fun ν => deriv (speed (b ν)) 0)]

/-- The quotient derivative in the real equation, multiplied by kᵢ,
has the exact denominator-free form from Section 9. -/
theorem regular_equation (h : Raw c x e) (hJ : 0 < c.J) (hR : c.M c.R = 0)
    (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) (u : Data ι E)
    (δ : Dir ι → Change ι E) (b : Dir ι → Curve ι E)
    (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν))
    (dR : Dir ι → E) (dJ : Dir ι → ℝ)
    (hR' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).R) (dR ν) 0)
    (hJ' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).J) (dJ ν) 0) (i : ι)
    (r : ℝ) (hk : u.k i = c.J * r) :
    c.JL (fun ν => deriv (Bcurve (b ν) i) 0) =
      c.J • c.ehat e i + c.M (e.compat i) - e.k i • c.R -
        r • bracket c (fun ν => (δ ν).V) dR dJ := by
  rw [equation h hJ hR hRi u δ b hb dR dJ hR' hJ' i]
  simp only [fun ν => (hasDerivAt_speed hJ (hb ν) (hR' ν) (hJ' ν)).deriv]
  rw [regular_product hJ hR (fun ν => (δ ν).V) dR dJ (u.k i) r hk]

/-- Splitting the two sources into their linear parts and remainders
leaves only the regular bracket in the local term. The inputs Lc and Lk
are the linear parts already evaluated on the commuted state. -/
theorem split_source (c : Coeff ι E) (e : Errors ι E) (i : ι)
    (Lc ec : E) (Lk ek : ℝ)
    (hc : e.compat i = Lc + ec) (hk : e.k i = Lk + ek)
    (dV dR : Dir ι → E) (dJ : Dir ι → ℝ) (r : ℝ) :
    c.J • c.ehat e i + c.M (e.compat i) - e.k i • c.R - r • bracket c dV dR dJ =
      c.M ec - ek • c.R + c.J • c.ehat e i +
        (c.M Lc - Lk • c.R - r • bracket c dV dR dJ) := by
  rw [hc, hk, map_add, add_smul]
  abel

end
end Cusp.Corrected

