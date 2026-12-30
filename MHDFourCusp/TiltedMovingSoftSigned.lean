import MHDFourCusp.TiltedMovingSoftCoefficient
import MHDFourCusp.TiltedMovingSoftSpacing
import MHDFourCusp.TiltedJointNative

/-!
# Signed lower work at the chosen derivative base

All time and multiplier gains below are evaluated at the same point
and with the same power as the two source estimates.
-/
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 5000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis)
open Recovery.Product
open LowerMaterial
open Higher (plainSize)
open PressureEnergy (Fields totalDiv)

variable {k : Cut} {x : Point} {m ε M L c P A B K C w : ℝ}

private theorem sum_signed {ι : Type} (I : Finset ι) (u D Q T B Y W : ι → ℝ)
    (k r E : ℝ)
    (he : ∀ i ∈ I, D i + k * Q i + r * T i = B i + Y i)
    (hw : (∑ i ∈ I, (u i)^2 * |Y i - W i|) ≤
      (k * (∑ i ∈ I, (u i)^2 * Q i))/2 + (r * (∑ i ∈ I, (u i)^2 * T i))/2 + E) :
    (∑ i ∈ I, (u i)^2 * D i) + (k * (∑ i ∈ I, (u i)^2 * Q i))/2 +
      (r * (∑ i ∈ I, (u i)^2 * T i))/2 ≤ (∑ i ∈ I, (u i)^2 * (B i + W i)) + E := by
  have hq :
      (∑ i ∈ I, (u i)^2 * D i) + k*(∑ i ∈ I, (u i)^2 * Q i) +
        r*(∑ i ∈ I, (u i)^2 * T i) ≤
      (∑ i ∈ I, (u i)^2 * (B i + W i)) + ∑ i ∈ I, (u i)^2 * |Y i - W i| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    linarith only [congrArg (fun z => (u i)^2 * z) (he i hi),
      mul_le_mul_of_nonneg_left (le_abs_self (Y i-W i)) (sq_nonneg (u i))]
  linarith only [hq,hw]

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem plain_gains (w : ℝ) : 0 ≤ k.normalGain w x ∧ 0 ≤ k.spacingGain w x := by
  let d := h.transport
  let f := k.G.fields
  let p := k.F x
  let a := k.a x
  let R := Ring.inverse (f.lowerClockMatrix p a)
  have hQ (z : State) : 0 ≤ f.A p z (R z) :=
    (mul_nonneg (by norm_num) (ConeSpeed.metric_nonneg d.frame.state z)).trans
      (f.lowerClockInverse_damping p a d.frame.state h.speed d.slope R
        (fun y => (f.lowerClockMatrix_ringInverse p a d.frame.state h.speed d.slope y).2) z)
  have hN : 0 ≤ k.normalMass w x :=
    Finset.sum_nonneg fun α _ => mul_nonneg (sq_nonneg _) (hQ _)
  have hr := (mul_pos (mul_pos h.central.1 h.positive) d.positive).le.trans h.falls
  exact ⟨mul_nonneg (mul_pos h.positive h.row_price.1).le hN,
    mul_nonneg hr (h.plain_mass w).1⟩

theorem signed_at (hg : k.Germs x) (hw : w ∈ Set.Ioc 0 1) :
    work (Hierarchy.lower k.N) k.lowFlux w x + k.normalGain w x/2 + k.spacingGain w x/2 ≤
      k.squareSum w (k.remaining x) + (c*k.g x*ε/2)*(plainSize k.q k.F ε k.N w x)^2 := by
  let p := k.F x
  let f := k.G.fields
  let R := Ring.inverse (f.lowerClockMatrix p (k.a x))
  let V := fun α => f.M p (k.G.Z (k.W α) p)
  let Q := fun α => f.A p (V α) (R (V α))
  let T := fun α => LowerMaterial.mass k.G (k.W α) k.t k.d₀ k.g x
  have same : work (Hierarchy.lower k.N) k.lowFlux w x =
      k.squareSum w (fun α => totalDiv (k.lowFlux α) x) := by
    simp only [work,squareSum,sq_weight hw.1.le]
  rw [same]
  exact sum_signed (Hierarchy.lower k.N) (fun α => w ^ power α)
    (fun α => totalDiv (k.lowFlux α) x) Q T (k.back x)
    (fun α => fullRow k.G (k.W α) p (k.a x) (k.g x))
    (fun α => rowRemainder k.G (k.W α) p (k.a x) (k.g x))
    (k.g x * f.m' p) (k.compression x)
    ((c*k.g x*ε/2)*(plainSize k.q k.F ε k.N w x)^2)
    (h.equation hg) (h.coefficient_work hw)

theorem ordinary_at {b : RowBounds} (hd : (k.row b x m ε M L P A).Regular)
    (hw : w ∈ Set.Ioc 0 1) (hmw : m ≤ w)
    (hlow : ∀ β : Word, β.length ≤ k.N → 2*β.length ≤ k.N+1 →
      w ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state k.q ∘ k.F) x‖ ≤ b.low)
    (hC : k.coefficientBudget b M L P ≤ C) :
    let S := plainSize k.q k.F ε k.N w x
    k.squareSum w (k.ordinary x) ≤ (k.gains w x + c*k.g x*ε*S^2)/8 +
      m ^ (-(4/5:ℝ)) * k.spacingCost b P A * S^2 := by
  intro S
  let d := k.row b x m ε M L P A
  let e := d.weighted w
  obtain ⟨_,_,_,_,_,_,hp,hν,hcut,hx⟩ := h.parameters
  have hrow := d.native_at hd hw hmw hlow h.falls hν hcut hx hC hp
  have hsum : k.squareSum w (k.ordinary x) ≤ e.total :=
    Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
  refine (hsum.trans hrow).trans_eq ?_
  change _ = (d.g d.x * d.f.m' d.p * e.Q₀ + d.r*e.V + c*d.g d.x*d.ε*(d.plain w)^2)/8 +
    d.m ^ (-(4/5:ℝ))*d.errorCost*(d.plain w)^2
  ring

end Core
#print axioms Core.plain_gains
#print axioms Core.signed_at
#print axioms Core.ordinary_at
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
