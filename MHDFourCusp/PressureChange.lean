import MHDFourCusp.PressureStrip
import MHDFourCusp.PlaneRate

/-!
# The double zero in pressure coordinates

At the contact, division by the pressure slope contributes one inverse
power. Differentiating twice in the new label contributes two more.
For the time derivative we stay on the incoming side.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.Pressure
open PlaneEquations Set Filter
open scoped Topology
noncomputable section

/-- If a numerator vanishes to second order, no derivatives of the
denominator survive in the second derivative of the quotient. -/
theorem quotient_jet {J μ : ℝ → ℝ} {b : ℝ}
    (hJ : ∀ᶠ x in 𝓝 b, DifferentiableAt ℝ J x)
    (hμ : ∀ᶠ x in 𝓝 b, DifferentiableAt ℝ μ x)
    (hJ' : DifferentiableAt ℝ (deriv J) b) (hμ' : DifferentiableAt ℝ (deriv μ) b)
    (hz : J b = 0) (hs : deriv J b = 0) (hn : μ b ≠ 0) :
    let F := fun x => J x / μ x
    F b = 0 ∧ deriv F b = 0 ∧ deriv (deriv F) b = deriv (deriv J) b / μ b := by
  let F := fun x => J x / μ x
  have hd : deriv F =ᶠ[𝓝 b]
      (fun x => (deriv J x * μ x - J x * deriv μ x) / μ x ^ 2) := by
    filter_upwards [hJ,hμ,hμ.self_of_nhds.continuousAt.eventually_ne hn] with x hx hx' hn'
    exact (hx.hasDerivAt.div hx'.hasDerivAt hn').deriv
  have dμ := hμ.self_of_nhds.hasDerivAt
  have h₁ := (hJ'.hasDerivAt.mul dμ).sub (hJ.self_of_nhds.hasDerivAt.mul hμ'.hasDerivAt)
  have h₂ := (h₁.div (dμ.pow 2) (pow_ne_zero 2 hn)).congr_of_eventuallyEq hd
  refine ⟨by simp [hz],?_,?_⟩
  · change deriv F b = 0
    simp [hd.self_of_nhds,hz,hs]
  · change deriv (deriv F) b = _
    rw [h₂.deriv,hz,hs]
    field_simp
    ring

/-- Chain rule at a critical label. Only the derivative of the inverse
map appears in the final answer. -/
theorem compose_jet {F A : ℝ → ℝ} {b : ℝ}
    (hF : ∀ᶠ x in 𝓝 (A b), DifferentiableAt ℝ F x)
    (hA : ∀ᶠ x in 𝓝 b, DifferentiableAt ℝ A x)
    (hF' : DifferentiableAt ℝ (deriv F) (A b)) (hA' : DifferentiableAt ℝ (deriv A) b)
    (hs : deriv F (A b) = 0) :
    deriv (F ∘ A) b = 0 ∧ deriv (deriv (F ∘ A)) b = deriv (deriv F) (A b) * deriv A b ^ 2 := by
  have da := hA.self_of_nhds
  have he : deriv (F ∘ A) =ᶠ[𝓝 b] fun x => deriv F (A x) * deriv A x := by
    filter_upwards [hA,da.continuousAt.eventually hF] with x ha hf
    exact (hf.hasDerivAt.comp x ha.hasDerivAt).deriv
  have hd := ((hF'.hasDerivAt.comp b da.hasDerivAt).mul hA'.hasDerivAt).congr_of_eventuallyEq he
  constructor
  · simp [he.self_of_nhds,hs]
  · rw [hd.deriv,Function.comp_apply,hs]
    ring

/-- Relabel a spacing by the actual inverse from the pressure strip. -/
theorem Strip.curvature {f : Scalar} {I : Set ℝ} {b r t : ℝ}
    (h : Strip f I b r) (ht : t ∈ I) (hf : f (t,b) = 0)
    {J : ℝ → ℝ} (hJ : ∀ᶠ x in 𝓝 b, DifferentiableAt ℝ J x)
    (hμ : ∀ᶠ x in 𝓝 b, DifferentiableAt ℝ (deriv (fiber f t)) x)
    (hμ' : DifferentiableAt ℝ (deriv (deriv (fiber f t))) b)
    (hz : J b = 0) (hs : deriv J b = 0) (hc : 0 < deriv (deriv J) b) :
    let μ := deriv (fiber f t)
    let A := fiber (inverse f b r) t
    let J' := (fun x => J x / μ x) ∘ A
    J' 0 = 0 ∧ deriv J' 0 = 0 ∧ deriv (deriv J') 0 = deriv (deriv J) b / μ b ^ 3 ∧
    0 < deriv (deriv J') 0 := by
  intro μ A J'
  let F := fun x => J x / μ x
  have ha : A 0 = b := h.at_center t ht hf
  have hα : |(0:ℝ)| < r/4 := by rw [abs_zero]; linarith [h.radius]
  have hp : 0 < μ b := lt_of_lt_of_le (by norm_num)
    (h.derivative t ht b ⟨sub_le_self _ h.radius.le,le_add_of_nonneg_right h.radius.le⟩)
  have hj := quotient_jet hJ hμ (differentiableAt_of_deriv_ne_zero hc.ne') hμ' hz hs hp.ne'
  have h₁ : ∀ᶠ x in 𝓝 b, DifferentiableAt ℝ F x := by
    filter_upwards [hJ,hμ,hμ.self_of_nhds.continuousAt.eventually_ne hp.ne'] with x hx dx nx
    exact hx.div dx nx
  have h₂ : DifferentiableAt ℝ (deriv F) b := by
    apply differentiableAt_of_deriv_ne_zero
    rw [show deriv (deriv F) b = _ from hj.2.2]
    exact div_ne_zero hc.ne' hp.ne'
  have h₃ : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt A (μ (A x))⁻¹ x := by
    filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (gt_mem_nhds hα)] with x hx
    exact h.inverse_deriv ht hx
  have h₄ : DifferentiableAt ℝ (deriv A) 0 := by
    have hder : DifferentiableAt ℝ μ (A 0) := ha.symm ▸ hμ.self_of_nhds
    have hd := (hder.comp 0 h₃.self_of_nhds.differentiableAt).inv
      (show (μ ∘ A) 0 ≠ 0 by simp [ha,hp.ne'])
    exact hd.congr_of_eventuallyEq (h₃.mono fun _ hx => hx.deriv)
  have hh := compose_jet (F := F) (A := A) (b := 0)
    (ha.symm ▸ h₁) (h₃.mono fun _ hx => hx.differentiableAt) (ha.symm ▸ h₂) h₄
    (by rw [ha]; exact hj.2.1)
  have eq : deriv (deriv J') 0 = deriv (deriv J) b / μ b^3 := by
    rw [show deriv (deriv J') 0 = _ from hh.2,h₃.self_of_nhds.deriv,ha,
      show deriv (deriv F) b = _ from hj.2.2]
    change deriv (deriv J) b / μ b * (μ b)⁻¹ ^ 2 = _
    ring
  refine ⟨?_,hh.1,eq, eq.symm ▸ div_pos hc (pow_pos hp 3)⟩
  change F (A 0) = 0
  rw [ha]
  exact hj.1
end
end MHDFourCusp.MHD.Pressure
