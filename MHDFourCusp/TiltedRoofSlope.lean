import MHDFourCusp.TiltedCutoffSlope
import Mathlib.Tactic.Positivity

/-! The roof lift can taper strictly outside the support of the graph
gradient. Its slope then never spends the slope already used by the
true cut. In particular the core cut need not have a strict slope gap. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology BigOperators
namespace MHDFourCusp.TiltedCutoff

def lift (R φ : Space → ℝ) (d : ℝ) (x : Space) : ℝ := R x+d*φ x
def slopeSize (R : Space → ℝ) (x : Space) : ℝ := ∑ j, |g R x j|

theorem lift_grad {R φ : Space → ℝ} {x : Space}
    (hR : DifferentiableAt ℝ R x) (hφ : DifferentiableAt ℝ φ x) (d : ℝ) (j : Fin 3) :
    g (lift R φ d) x j = g R x j + d*g φ x j := by
  unfold g lift
  rw [(hR.hasFDerivAt.add (hφ.hasFDerivAt.const_mul d)).fderiv]
  rfl

/-- The lift height is chosen uniformly for every cut with the same
bound on the taper derivative. Where the cut is not flat, the lift is
locally of constant height. -/
theorem uniform_roof_lift (cap M r : ℝ)
    (hc : 0 < cap) (hM : 0 ≤ M) (hr : 0 < r) :
    ∃ d > 0, d < r ∧
      ∀ (R φ : Space → ℝ),
      (∀ x, DifferentiableAt ℝ R x ∧ DifferentiableAt ℝ φ x) →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      (∀ x, slopeSize R x ≤ cap) →
      (∀ x, slopeSize φ x ≤ M) →
      (∀ x, (∀ j, g R x j = 0) ∨ (∀ j, g φ x j = 0)) →
      ∀ x, 0 ≤ lift R φ d x - R x ∧ lift R φ d x - R x < r ∧
        slopeSize (lift R φ d) x ≤ cap := by
  let d := min (r/2) (cap/(M+1))
  have dpos : 0 < d := lt_min (half_pos hr) (by positivity)
  have dr : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have dM : d*M ≤ cap := by
    have hh := (le_div_iff₀ (by positivity : 0 < M+1)).mp
      (min_le_right (r/2) (cap/(M+1)))
    linarith only [hh,dpos]
  refine ⟨d,dpos,dr,?_⟩
  intro R φ hdiff hφ hR hφ' hdis x
  have he : lift R φ d x - R x = d*φ x := by unfold lift; linarith
  refine ⟨by rw [he]; exact mul_nonneg dpos.le (hφ x).1,?_,?_⟩
  · rw [he]
    exact (mul_le_of_le_one_right dpos.le (hφ x).2).trans_lt dr
  · unfold slopeSize
    simp_rw [lift_grad (hdiff x).1 (hdiff x).2]
    rcases hdis x with h | h
    · simp only [h,zero_add,abs_mul,abs_of_pos dpos,← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hφ' x) dpos.le).trans dM
    · simpa only [h,mul_zero,add_zero] using hR x

/-- Nest the normal taper radii. The graph cutoff becomes flat before
the roof leaves its plateau; this is the disjointness condition in
`uniform_roof_lift`. -/
theorem nested_normal_tapers (a L b : ℝ) (χ ψ : ℝ → ℝ) (h : Space → ℝ)
    (hLb : L < b) (hχ : ∀ y, L < |y| → χ y = 0)
    (hψ : ∀ y, |y| < b → ψ y = 1) (x : Space) :
    (∀ j, g (localized a χ h) x j = 0) ∨ (∀ j, g (ψ ∘ axis) x j = 0) := by
  by_cases hx : L < |axis x|
  · exact Or.inl (grad_outside a χ h L hχ hx)
  · right
    intro j
    have hx' : |axis x| < b := (le_of_not_gt hx).trans_lt hLb
    have he : (ψ ∘ axis) =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [(isOpen_lt axis.continuous.abs continuous_const).mem_nhds hx'] with p hp
      exact hψ _ hp
    rw [g,he.fderiv_eq,fderiv_const]
    rfl

end MHDFourCusp.TiltedCutoff
#print axioms MHDFourCusp.TiltedCutoff.uniform_roof_lift
#print axioms MHDFourCusp.TiltedCutoff.nested_normal_tapers
