import MHDFourCusp.TiltedMixedPrincipal
import MHDFourCusp.PressureLeading
import MHDFourCusp.TiltedTopSpeed

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D HasD clockChange clockChange_time)
open Divergence (dt)

/-- Native spacing is pulled back as a scalar, with one factor of the lapse. -/
theorem pulled_spacing_time (q : Chart) (t : Point →L[ℝ] ℝ)
    (g : Point → ℝ) (x : Point) (ht : t dt = 1)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0)
    (hv : q.Valid (clockChange t dt g x)) :
    D dt (q.J ∘ clockChange t dt g) x =
      g x * D dt q.J (clockChange t dt g x) := by
  let k := clockChange t dt g
  have hcomp := (HasD.eval (hv.J_D dt).diff (g x • dt)).comp
    (z := x) (a := dt) (f := k) (clockChange_time t dt g x hg ht h0)
  have h := hcomp.value
  change D dt (q.J ∘ k) x = D (g x • dt) q.J (k x) at h
  simpa only [D,map_smul,smul_eq_mul] using h

/-- After the commuted divided equation is multiplied by its lapse,
the negative time-singleton coefficient contains the pulled spacing rate. -/
theorem signed_pulled_spacing (q : Chart) (t : Point →L[ℝ] ℝ)
    (g : Point → ℝ) (x : Point) (ht : t dt = 1)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0)
    (hv : q.Valid (clockChange t dt g x)) (α : Word) (F : State) :
    g x • (-((α.count none : ℝ) * D dt q.J (clockChange t dt g x)) • F) =
      (-((α.count none : ℝ) * D dt (q.J ∘ clockChange t dt g) x)) • F := by
  rw [pulled_spacing_time q t g x ht hg h0 hv,smul_smul]
  congr 1
  ring

/-- The scalar Young estimate for the two companion images in (1).
`pz` and `pb` are the respective tilted metric squares. -/
theorem clock_pair_quadratic_loss
    (η P T ζ b q₀ pz pb cross : ℝ)
    (qpos : 0 < q₀)
    (hZ : q₀ * ζ^2 ≤ pz) (hB : q₀ * b^2 ≤ pb)
    (hT : η * T ≤ q₀ / 2) (hx : |cross| ≤ η * b * (P * ζ + T * b)) :
    |cross| ≤ pb + (η^2 * P^2 / (2 * q₀^2)) * pz := by
  have hq : q₀ ≠ 0 := ne_of_gt qpos
  have hy : η * P * ζ * b ≤ q₀ / 2 * b^2 + (η^2 * P^2 / (2 * q₀)) * ζ^2 := by
    have hsq := mul_nonneg (show 0 ≤ q₀ / 2 by positivity)
      (sq_nonneg (b - η * P * ζ / q₀))
    have he : q₀ / 2 * (b - η * P * ζ / q₀)^2 =
        q₀ / 2 * b^2 + (η^2 * P^2 / (2 * q₀)) * ζ^2 - η * P * ζ * b := by
      field_simp [hq]
      <;> ring
    rw [he] at hsq
    linarith
  have hb := mul_le_mul_of_nonneg_right hT (sq_nonneg b)
  let k := η^2 * P^2 / (2 * q₀^2)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hz := mul_le_mul_of_nonneg_left hZ hk
  have hEq : k * (q₀ * ζ^2) = (η^2 * P^2 / (2 * q₀)) * ζ^2 := by
    dsimp [k]
    field_simp [hq]
    <;> ring
  rw [hEq] at hz
  have hsplit : η * b * (P * ζ + T * b) = η * P * ζ * b + (η * T) * b^2 := by ring
  rw [hsplit] at hx
  linarith

end MHDFourCusp.MHD.PressureWord.Recovery.Product
