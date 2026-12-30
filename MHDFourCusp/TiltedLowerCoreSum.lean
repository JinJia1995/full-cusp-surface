import MHDFourCusp.TiltedLowerSquare

/-!
# A common normal square on the core of the tilted cut

At a fixed point let Z be the longitudinal columns and E the inputs of
the sources in the image of the normal matrix M. Include the lapse in E.
The inverse clock L occurs in the same order in the source and the
damping. We sum over the words before comparing the unweighted lower
mass H with the corrected mass T. The bound for the input is a sum of
squares, so the multiplicity of a repeated lower word is counted once
in this bound.

The compression is measured in the pulled time variable. The derivative
of the multiplier is measured in the physical label variable.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy.Fields
open Cusp

variable {ι : Type} (f : Fields) (p : Point) (a : Fin 2 → ℝ)
  (I : Finset ι) (u : ι → ℝ) (Z E : ι → State)

def lowerImageWork : ℝ :=
  let K := f.lowerClockMatrix p a
  let N := K - f.m p • f.M p
  let L := Ring.inverse K
  ∑ i ∈ I, (u i)^2 * |2 * f.A p (N (Z i)) (L (f.M p (E i)))|

def lowerNormalSum : ℝ :=
  let L := Ring.inverse (f.lowerClockMatrix p a)
  ∑ i ∈ I, (u i)^2 * f.A p (f.M p (Z i)) (L (f.M p (Z i)))

theorem lower_image_sum
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hm : |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (hw : ∀ i ∈ I, 0 ≤ u i) {δ : ℝ} (hδ : 0 < δ) :
    f.lowerImageWork p a I u Z E ≤ δ * f.lowerNormalSum p a I u Z +
      (6 * ‖f.A p‖ / δ) * ∑ i ∈ I, (u i * ‖E i‖)^2 := by
  unfold lowerImageWork lowerNormalSum
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi =>
    f.lower_nonJ_absorb p a hu hs ha hm (Z i) (E i) (hw i hi) hδ le_rfl

/-- This form can be used after combining several sources inside E.
The threshold is independent of the spacing and its minimum.
When the multiplier has derivative ν₀ / ε, the right hand side of
the threshold equals c ν₀. The estimate needs no amplitude gain in E.
Here B bounds the square of the input in the old mass, R is the cost
of recovering that mass and r is the compression. -/
theorem lower_image_core
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hm : |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (hw : ∀ i ∈ I, 0 ≤ u i)
    {g ε c r B R H T S : ℝ}
    (hg : 0 < g) (hd : 0 < f.m' p)
    (hr : c*g*ε ≤ r) (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hT : 0 ≤ T) (hHT : H ≤ R*T)
    (hE : (∑ i ∈ I, (u i * ‖E i‖)^2) ≤ g^2 * B * (H + S^2))
    (hsmall : 24 * ‖f.A p‖ * B * R ≤ c * ε * f.m' p) :
    f.lowerImageWork p a I u Z E ≤
      (g*f.m' p/2) * f.lowerNormalSum p a I u Z +
      (r/2)*T + (c*g*ε/2)*S^2 := by
  have hδ : 0 < g*f.m' p/2 := by positivity
  have hy := f.lower_image_sum p a I u Z E hu hs ha hm hw hδ
  let d := f.m' p
  have hd' : 0 < d := hd
  have hz : H + S^2 ≤ R*(T + S^2) := by
    rw [mul_add]
    exact add_le_add hHT (le_mul_of_one_le_left (sq_nonneg S) hR)
  have h1 : (6*‖f.A p‖ / (g*d/2)) * (∑ i ∈ I, (u i * ‖E i‖)^2) ≤
      (r/2)*T + (c*g*ε/2)*S^2 := by
    calc
      _ ≤ (6*‖f.A p‖ / (g*d/2)) * (g^2 * B * (R*(T + S^2))) := by
        exact mul_le_mul_of_nonneg_left (hE.trans
          (mul_le_mul_of_nonneg_left hz (by positivity))) (by positivity)
      _ = (24 * ‖f.A p‖ * B * R) * ((g/(2*d)) * (T + S^2)) := by
        field_simp <;> ring
      _ ≤ (c*ε*d) * ((g/(2*d)) * (T + S^2)) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = (c*g*ε/2)*T + (c*g*ε/2)*S^2 := by field_simp <;> ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hr]) hT) le_rfl
  rw [add_assoc]
  exact hy.trans (add_le_add_left h1 _)

end MHDFourCusp.MHD.PressureEnergy.Fields
