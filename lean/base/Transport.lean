import Compatible

/-!
# Transport identities from the two value equations

Write D for the derivative in time plus σ times the derivative in the
label. Differentiating the value equations produces the terms σ ∂ₐF
and σ ∂ᵢJ. Equality of mixed derivatives of Φ changes ∂ᵢJ to ∂ₐKᵢ,
so in each equation the corresponding term combines with the time
derivative to give D. These identities precede any expansion of the
coefficients and do not require positive spacing.
-/

namespace Cusp.FromGraph

open Filter Chain
open scoped ContDiff Topology

variable {κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → X} {t a y : κ} {x : X} {σ : X → ℝ}

/-- Apply the label derivative to the state equation and use F = ∂ₐU.
The only derivative of σ remaining on the right is the label derivative. -/
theorem transport_F {U F G : X → E}
    (hU : ContDiff ℝ ∞ U) (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) (hσ : DifferentiableAt ℝ σ x)
    (ha : mixed e [a] U =ᶠ[𝓝 x] F)
    (ht : mixed e [t] U =ᶠ[𝓝 x] fun z => -G z - σ z • F z) :
    mixed e [t] F x + σ x • mixed e [a] F x =
      -mixed e [a] G x - mixed e [a] σ x • F x := by
  have hd := hG.hasFDerivAt.neg.sub (hσ.hasFDerivAt.smul hF.hasFDerivAt)
  have he := cross_derivatives hU ha ht hF.hasFDerivAt hd
  change mixed e [t] F x =
    -mixed e [a] G x - (σ x • mixed e [a] F x + mixed e [a] σ x • F x) at he
  rw [he]
  abel

variable {Φ J K Λ : X → ℝ}

/-- Apply a transverse derivative to the position equation. The
commutation needed for the transport term follows from the two spatial
derivatives of the same potential. -/
theorem transport_K
    (hΦ : ContDiff ℝ ∞ Φ) (hJ : DifferentiableAt ℝ J x) (hK : DifferentiableAt ℝ K x)
    (hΛ : DifferentiableAt ℝ Λ x) (hσ : DifferentiableAt ℝ σ x)
    (ha : mixed e [a] Φ =ᶠ[𝓝 x] J) (hy : mixed e [y] Φ =ᶠ[𝓝 x] K)
    (ht : mixed e [t] Φ =ᶠ[𝓝 x] fun z => Λ z - J z * σ z) :
    mixed e [t] K x + σ x * mixed e [a] K x =
      mixed e [y] Λ x - J x * mixed e [y] σ x := by
  have hd := hΛ.hasFDerivAt.sub (hJ.hasFDerivAt.mul hσ.hasFDerivAt)
  have he := cross_derivatives hΦ hy ht hK.hasFDerivAt hd
  change mixed e [t] K x =
    mixed e [y] Λ x - (J x * mixed e [y] σ x + σ x * mixed e [y] J x) at he
  have hc : mixed e [a] K x = mixed e [y] J x :=
    cross_derivatives hΦ hy ha hK.hasFDerivAt hJ.hasFDerivAt
  rw [he, hc]
  abel

/-- Taking the label direction in the previous identity gives the
transport equation for the spacing itself. -/
theorem transport_J
    (hΦ : ContDiff ℝ ∞ Φ) (hJ : DifferentiableAt ℝ J x)
    (hΛ : DifferentiableAt ℝ Λ x) (hσ : DifferentiableAt ℝ σ x)
    (ha : mixed e [a] Φ =ᶠ[𝓝 x] J)
    (ht : mixed e [t] Φ =ᶠ[𝓝 x] fun z => Λ z - J z * σ z) :
    mixed e [t] J x + σ x * mixed e [a] J x =
      mixed e [a] Λ x - J x * mixed e [a] σ x :=
  transport_K hΦ hJ hJ hΛ hσ ha ha ht

end Cusp.FromGraph
