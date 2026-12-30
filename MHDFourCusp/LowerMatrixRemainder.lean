import MHDFourCusp.LowerMatrixCoefficients

/-!
# The terms with an undifferentiated multiplier

The small parameter in this estimate is the value of m at the
point. Its derivative comes with a factor of J. We rescale the two
scalar arguments of the upstream estimate to retain this distinction
even when the cut-off is not normalized.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


def remainderCost (L m d j : ℝ) :=
  3*L^3*|m| + 8*L^3*(2+|d|)*j + 2*L^2*Real.sqrt j

variable {f : Fields}

theorem normal_error (hj : 0 ≤ f.J x) (hb : CoefficientBounds f x L)
    (hm : |f.m x| ≤ 1) :
    ‖f.normalError x‖ ≤
      3*L^3*|f.m x| + 6*L^3*(2 + |f.m' x|)*f.J x := by
  let t := 1 + |f.m' x|
  have ht : 0 < t := by unfold t; positivity
  let δ := |f.m x| / (2*t)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have he : 2*t*δ = |f.m x| := mul_div_cancel₀ _ (by positivity)
  have hv : |f.m x / t| ≤ 2*δ := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,← he]
    exact le_of_eq (by ring)
  have hw : |f.m' x / t| ≤ 1 := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have hu := Multiplier.remainder_bound (E := Form State)
    hj ht.le hδ (he.le.trans hm) hv hw hb.large
    hb.Jt hb.Ja hb.drift hb.drift_a hb.A hb.B hb.At hb.Aa hb.Bt hb.Ba hb.Qa
  rw [mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne'] at hu
  refine hu.trans_eq ?_
  rw [← he]
  unfold t
  ring

theorem remainder (h : Smooth q x)
    (hb : CoefficientBounds (graph q cut ν).fields x L)
    (hm : |(graph q cut ν).fields.m x| ≤ 1) :
    let f := (graph q cut ν).fields
    ‖f.remainder x‖ ≤ remainderCost L (f.m x) (f.m' x) (q.J x) := by
  let f := (graph q cut ν).fields
  have hj : 0 ≤ f.J x := h.valid.positive.le
  have hr : PressureEnergy.Regular (Top.base q).fields x :=
    PressureEnergy.Solution.regular h.valid (differentiableAt_const _) 0
  have ht : ‖∑ i, partialD (.y i) (f.flux (.y i)) x‖ ≤
      2*L*f.J x + 2*L^2*Real.sqrt (f.J x) :=
    hr.transverse_remainder hj (f := (Top.base q).fields)
      (L := L) (by exact ⟨hb.large,hb.Jt,hb.Ja,hb.drift,hb.drift_a,hb.A,hb.B,hb.At,
        hb.Aa,hb.Bt,hb.Ba,hb.Qa,hb.AD,hb.ADy,hb.Jy⟩)
  have hl := zero_le_one.trans hb.large
  have h₁ : L ≤ L^3 := le_self_pow₀ hb.large (by decide)
  have h₂ := mul_le_mul_of_nonneg_right
    (h₁.trans (le_mul_of_one_le_right (pow_nonneg hl _)
      (show 1 ≤ 2 + |f.m' x| by linarith [abs_nonneg (f.m' x)]))) hj
  change ‖f.remainder x‖ ≤ remainderCost L (f.m x) (f.m' x) (f.J x)
  refine (Multiplier.bound_add (E := Form State) (normal_error (f := f) hj hb hm) ht).trans ?_
  unfold remainderCost
  linarith only [h₂]

def defect (f : Fields) (x : Point) (z : State) :=
  partialD .a f.B x z z + f.remainder x z z

variable {G : ℝ} {K : Set Q}

theorem bound (h : Smooth q x) (hs : Separation q.e K G) (hk : state q x ∈ K)
    (hb : CoefficientBounds (graph q cut ν).fields x L)
    (hm : |(graph q cut ν).fields.m x| ≤ 1) (z : State) :
    let f := (graph q cut ν).fields
    |defect f x z| ≤ G * L * ‖(Top.c q x).M z‖ * ‖z‖ +
      remainderCost L (f.m x) (f.m' x) (q.J x) * ‖z‖^2 := by
  refine (abs_add_le _ _).trans (add_le_add (quadratic h hs hk hb z) ?_)
  rw [sq,← mul_assoc]
  exact StripNorm.lower_form_abs (remainder h hb hm) le_rfl le_rfl

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
