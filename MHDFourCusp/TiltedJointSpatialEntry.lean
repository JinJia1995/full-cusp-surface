import MHDFourCusp.TiltedJointSpatial
import MHDFourCusp.TiltedMaterialTransport

/-!
# Sum of the spatial cross terms of the actual entrance columns

Each of the two transverse derivatives and the label derivative uses
a word of length at most N. The factor from differentiating the
coefficient of Z is estimated on the original word.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Fields)
open PressureRows (Chart D Axis dy db clockChange)
open Recovery.Product
open Divergence (dt)
open scoped ContDiff

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m ε P A B K : ℝ}

def entranceCrossCost (A P B : ℝ) := crossCost B A P (zCost P) (zCost P + 2*tCost P)

theorem TransportData.spatial_cross (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length < N) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let S := pulledScaledSize q F ε N m x
    (∀ i : Axis, PressureEnergy.axis (q.U p) i.succ ≤ 7/4) → |G.fields.m p| ≤ 1 →
    (m ^ power α)^2 * |spatialCross G W t d₀ g x| ≤
      entranceCrossCost A P B * spatialLoss m * S^2 := by
  intro G F p W S hs hμ
  have hj := d.weight.le.trans d.spacing
  have hD : |g x * G.fields.m p| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hμ).trans d.bound.lapse
  have hz := (entrance_column q t d₀ g cut ν x α N d.positive.le d.small d.weight
    d.tm d.inv d.coeff hα hN.le hj d.upper).2.2
  have hd (j : Index) (hj : Spatial j) := entrance_spatial_Z q t d₀ g cut ν x α N
    j hj d.positive.le d.small d.weight d.tm d.nm d.tr (d.diff.differentiableAt (by decide))
    d.normal d.inv d.coeff hα hN d.smooth.self_of_nhds d.spacing d.upper d.frame d.slope
  exact spatial_cross_paid G W t d₀ g x (m := m) (S := S) (B := zCost P)
    (C := zCost P + 2*tCost P) (Real.rpow_nonneg d.weight.le _) d.frame.state hs
    d.slope hj hD d.metric d.coeff.M (sigma_le d.small d.coeff) hz
    (fun i => hd (sideIndex i) (Or.inr ⟨i,rfl⟩)) (hd normalIndex (Or.inl rfl))

theorem TransportData.spatial_sum (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (N : ℕ) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g
    let S := pulledScaledSize q F ε N m x
    let I := Hierarchy.lower N
    (∀ i : Axis, PressureEnergy.axis (q.U p) i.succ ≤ 7/4) → |G.fields.m p| ≤ 1 →
    (∑ α ∈ I, (m ^ power α)^2 * |spatialCross G (W α) t d₀ g x|) ≤
      (I.card : ℝ) * entranceCrossCost A P B * spatialLoss m * S^2 := by
  intro G F p W S I hs hμ
  calc
    _ ≤ ∑ _α ∈ I, entranceCrossCost A P B * spatialLoss m * S^2 := by
      refine Finset.sum_le_sum fun α hα => d.spatial_cross α N ?_ (Hierarchy.below hα) hs hμ
      exact List.length_pos_iff.mpr (Finset.ne_of_mem_erase hα)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.TransportData.spatial_sum
