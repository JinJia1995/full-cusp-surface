import MHDFourCusp.TiltedMovingSoftLoad
import MHDFourCusp.TiltedMovingSoftMaterial
import MHDFourCusp.TiltedMovingSoftSigned

/-!
# Closing the physical background with the reduced density
-/
set_option autoImplicit false
set_option maxRecDepth 7800
set_option maxHeartbeats 4200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureEnergy (Graph Fields)
open PressureRows (Eigen)
open Recovery.Product
open LowerMaterial
open Higher (plainSize)

private theorem sum_back_at {I : Finset Word} (u b n r X Y : Word → ℝ) {g d μ S A P E B : ℝ}
    (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hX : (∑ α ∈ I, (u α)^2 * |X α|) ≤ (I.card : ℝ) * A * μ * S^2)
    (hY : (∑ α ∈ I, Y α) ≤ E * μ * S)
    (h : ∀ α ∈ I, (u α)^2 * |b α - X α| ≤
      (u α)^2 * ((g*n α + d*r α)/8) + μ * (B*S^2) + P*S*Y α) :
    (∑ α ∈ I, (u α)^2 * b α) ≤
      (g * (∑ α ∈ I, (u α)^2 * n α) + d * (∑ α ∈ I, (u α)^2 * r α)) / 8 +
      μ * ((I.card : ℝ)*(A+B)+P*E) * S^2 := by
  have hw (α : Word) (ha : α ∈ I) :
      (u α)^2 * b α ≤ (u α)^2 * |X α| +
        ((g * ((u α)^2 * n α) + d * ((u α)^2 * r α))/8 + μ * (B*S^2) + P*S*Y α) := by
    have hv : b α ≤ |X α| + |b α-X α| := by
      linarith only [le_abs_self (X α), le_abs_self (b α-X α)]
    linarith only [h α ha, mul_le_mul_of_nonneg_left hv (sq_nonneg (u α))]
  have hh := Finset.sum_le_sum hw
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hh
  linarith only [hh,hX,mul_le_mul_of_nonneg_left hY (mul_nonneg hP hS)]

variable {k : Cut} {b : RowBounds} {x : Point} {m w ε M L c P A B K C H R D Γ : ℝ}

def LowAt (k : Cut) (x : Point) (w ε U : ℝ) : Prop :=
  ∀ β : Word, β.length ≤ k.N → 2*β.length ≤ k.N+1 →
    w ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state k.q ∘ k.F) x‖ ≤ U

theorem transverse_at (hd : (k.row b x m ε M L P A).Regular)
    (hg : k.Germs x) (hΓ : normalClockSize k.t k.g k.N x ≤ Γ)
    (hw : w ∈ Set.Ioc 0 1) (hmw : m ≤ w) (low : k.LowAt x w ε b.low) :
    k.loads w x ≤ k.transverseCost b P Γ * spatialLoss m * plainSize k.q k.F ε k.N w x := by
  let d := k.row b x m ε M L P A
  have fee := d.totalLoad_sharp_at hd hw low (hg.image.differentiableAt (by simp))
  have loss : w ^ (-(3:ℝ)/10) ≤ spatialLoss m :=
    le_trans (show w ^ (-(3:ℝ)/10) ≤ spatialLoss w from
      Real.rpow_le_rpow_of_exponent_ge hw.1 hw.2 (by norm_num)) (loss_anti hd.lower hmw)
  have hv := zero_le_one.trans (spatialLoss_one hd.lower (hd.min.trans hd.spacing))
  exact fee.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left loss (d.totalLoadCost_nonneg hd)).trans
      (mul_le_mul_of_nonneg_right (transverse_le hd hΓ) hv)) (Real.sqrt_nonneg _))

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem back_at (a : k.BackgroundData x ε c M L A P H R D)
    (hd : (k.row b x m ε M L P A).Regular) (hg : k.Germs x)
    (hΓ : normalClockSize k.t k.g k.N x ≤ Γ)
    (hw : w ∈ Set.Ioc 0 1) (hmw : m ≤ w) (low : k.LowAt x w ε b.low) :
    k.squareSum w (k.back x) ≤ k.gains w x / 8 +
      spatialLoss m * k.backgroundCost A P B K H ε (k.transverseCost b P Γ) *
        (plainSize k.q k.F ε k.N w x)^2 := by
  have he := transverse_at hd hg hΓ hw hmw low
  let d := h.transport
  obtain ⟨e,U,hu,ht,hc,hsep⟩ := a.separate
  obtain ⟨hκ,hν,hm⟩ := h.central
  have hp := zero_le_one.trans d.coeff.one
  have ha := (norm_nonneg (k.G.fields.A (k.F x))).trans d.metric
  have hc₀ : 0 ≤ materialLoadCost A P := by
    unfold materialLoadCost qLoadCost loadCost uCost pCost zCost yCost
    positivity
  have hS : 0 ≤ plainSize k.q k.F ε k.N w x := Real.sqrt_nonneg _
  let X := fun α => spatialCross k.G (k.W α) k.t k.d₀ k.g x
  let Y := fun α => totalLoad k.G (k.W α) (k.F x) (k.g x) (w ^ power α)
  have hs := d.spatial_sum_at hw k.N h.speed h.amplitude
  have hX : 0 ≤ entranceCrossCost A P B := by
    have hb := d.bound.nonneg
    unfold entranceCrossCost crossCost tCost zCost yCost
    positivity
  have old := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (loss_anti d.weight hmw) (mul_nonneg (Nat.cast_nonneg _) hX)) (sq_nonneg _))
  refine sum_back_at (I := Hierarchy.lower k.N) (fun α => w ^ power α) (k.back x)
    (fun α => k.normalSquare α x) (fun α => k.rawMass α x) X Y
    (g := k.strength x) (d := k.compression x) (B := materialCost A P B K H (k.ν*ε))
    hc₀ hS old he ?_
  exact fun α hα => d.background_paid_at hw hmw α k.N hα hu ht hc hsep hκ hν h.positive h.falls
    a.height a.metric a.correction h.speed h.point.multiplier h.amplitude hm (h.column hg α)

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.transverse_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.back_at
