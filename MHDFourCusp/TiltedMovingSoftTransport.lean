import MHDFourCusp.TiltedMovingSoftSpatial
import MHDFourCusp.TiltedJointSpatialEntry

/-!
# Transverse work and spatial cross terms

The derivative loss in these two estimates is evaluated at w.
-/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open Joint.Higher (plainSize plain_geometry_and_state)
open scoped ContDiff

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m w ε P A B K : ℝ}

theorem TransportData.U_at (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (weight : w ∈ Set.Ioc 0 1)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length ≤ N) (i : Axis) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let S := plainSize q F ε N w x
    weightedNorm (q.J p) (w ^ power α) (U G W t d₀ g i x) ≤ uCost P * S := by
  intro G F p W S
  obtain ⟨hw,hs,_⟩ := plain_column q t d₀ g cut ν x α N d.positive.le d.small weight.1
    d.tm d.inv d.coeff hα hN (d.weight.le.trans d.spacing) d.upper
  have hP : 0 ≤ P := zero_le_one.trans d.coeff.one
  have hu : 0 ≤ uCost P := by unfold uCost pCost zCost yCost; positivity
  exact weightedNorm_bound (Real.rpow_pos_of_pos weight.1 _).le hu hs
    (U_norm q t d₀ g cut ν x W i d.positive d.coeff d.drift d.slope hw)

/-- Weight the transported equation before summing the direction
index. The exposure of the genuine row is linear in its norm. -/
theorem TransportData.U_work_at (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (weight : w ∈ Set.Ioc 0 1)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length < N) (i : Axis) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let S := plainSize q F ε N w x
    let a := lowerClockSlope t g x
    let L := direction (G.c p) a (g x)
    let Y := U G W t d₀ g i
    let u := w ^ power α
    Graph.ColumnC1 W p →
    u^2 * |G.fields.J p * G.fields.A p (Y x) (D L Y x)| ≤
      spatialLoss w * (workCost A P B K * S^2) +
        loadCost A P * S * transverseLoad G W p (g x) u i := by
  intro G F p W S a L Y u hW
  let r := lengthJ G p (Y x)
  let H := fun j => K * neighborCost q G t d₀ g x α w r j
  let H₀ := K * (spatialLoss w * (stepCost A P * S^2))
  have hj : 0 ≤ q.J p := d.weight.le.trans d.spacing
  have hm := weight.2
  have hP : 0 ≤ P := zero_le_one.trans d.coeff.one
  have hK := d.proj₀
  have hμ := spatialLoss_one weight.1 hm
  have hμ₀ := zero_le_one.trans hμ
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos weight.1 _).le
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hU : u * r ≤ Real.sqrt A * uCost P * S :=
    (lengthJ_norm G p (Y x) hj hu d.metric).trans
      ((mul_le_mul_of_nonneg_left (d.U_at weight α N hα hN.le i)
        (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hH : ∀ j, Spatial j → H j ≤ H₀ := by
    intro j hsp
    obtain ⟨hv,hz⟩ := plain_spatial_pair q t d₀ g cut ν x α N j hsp d.positive.le
      d.small weight.1 d.tm d.nm d.tr (d.diff.differentiableAt (by decide)) d.normal
      d.inv d.coeff hα hN hj d.upper d.frame d.slope
    exact mul_le_mul_of_nonneg_left
      (neighbor_bound q G t d₀ g x α j weight.1 hm hr hj d.metric hU hv hz) hK
  have hH₀ : 0 ≤ H₀ := by
    unfold H₀ stepCost uCost pCost zCost tCost yCost
    positivity
  have hN' := neighbor_work (c := G.c p) d.drift d.slope d.bound.lapse
    (sigma_le d.small d.coeff) hH₀ hH i
  obtain ⟨hw,hs,_⟩ := plain_column q t d₀ g cut ν x α N d.positive.le d.small weight.1
    d.tm d.inv d.coeff hα hN.le hj d.upper
  have hR := remainder_work G W t d₀ g x i hu hμ hP d.bound.nonneg hj d.metric hs hU
    (remainder_norm q t d₀ g cut ν x W i d.positive d.small d.coeff
      d.drift d.slope hw d.bound)
  have hwork := weighted_work q cut ν t d₀ g x α i d.tm d.nm d.tr d.diff d.time d.normal
    d.inv d.cont d.valid d.smooth weight.1 hm hK d.frame hW d.proj
  refine hwork.trans ?_
  rw [add_assoc]
  refine (add_le_add hR hN').trans_eq ?_
  unfold workCost H₀
  ring

theorem TransportData.spatial_cross_at (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (weight : w ∈ Set.Ioc 0 1)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length < N) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let S := plainSize q F ε N w x
    (∀ i : Axis, PressureEnergy.axis (q.U p) i.succ ≤ 7/4) → |G.fields.m p| ≤ 1 →
    (w ^ power α)^2 * |spatialCross G W t d₀ g x| ≤
      entranceCrossCost A P B * spatialLoss w * S^2 := by
  intro G F p W S hs hμ
  have hj := d.weight.le.trans d.spacing
  have hD : |g x * G.fields.m p| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hμ).trans d.bound.lapse
  have hz := (plain_column q t d₀ g cut ν x α N d.positive.le d.small weight.1
    d.tm d.inv d.coeff hα hN.le hj d.upper).2.2
  have hd (j : Index) (hj : Spatial j) := plain_spatial_Z q t d₀ g cut ν x α N
    j hj d.positive.le d.small weight.1 d.tm d.nm d.tr (d.diff.differentiableAt (by decide))
    d.normal d.inv d.coeff hα hN d.smooth.self_of_nhds (d.weight.le.trans d.spacing) weight.2 d.upper d.frame d.slope
  exact spatial_cross_paid G W t d₀ g x (m := w) (S := S) (B := zCost P)
    (C := zCost P + 2*tCost P) (Real.rpow_nonneg weight.1.le _) d.frame.state hs
    d.slope hj hD d.metric d.coeff.M (sigma_le d.small d.coeff) hz
    (fun i => hd (sideIndex i) (Or.inr ⟨i,rfl⟩)) (hd normalIndex (Or.inl rfl))

theorem TransportData.spatial_sum_at (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (weight : w ∈ Set.Ioc 0 1)
    (N : ℕ) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g
    let S := plainSize q F ε N w x
    let I := Hierarchy.lower N
    (∀ i : Axis, PressureEnergy.axis (q.U p) i.succ ≤ 7/4) → |G.fields.m p| ≤ 1 →
    (∑ α ∈ I, (w ^ power α)^2 * |spatialCross G (W α) t d₀ g x|) ≤
      (I.card : ℝ) * entranceCrossCost A P B * spatialLoss w * S^2 := by
  intro G F p W S I hs hμ
  calc
    _ ≤ ∑ _α ∈ I, entranceCrossCost A P B * spatialLoss w * S^2 := by
      refine Finset.sum_le_sum fun α hα => d.spatial_cross_at weight α N ?_ (Hierarchy.below hα) hs hμ
      exact List.length_pos_iff.mpr (Finset.ne_of_mem_erase hα)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.TransportData.U_work_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.TransportData.spatial_sum_at
