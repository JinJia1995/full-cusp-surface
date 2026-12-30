import MHDFourCusp.TiltedRowTopNormal
import MHDFourCusp.EntranceSpatialSidePaid

/-!
# Both transverse columns and the spatial sum

Only spatial letters occur in this sum. A missing letter contributes
zero by its multiplicity. Applying the spacing estimate therefore
never requires a bound on the time derivative of J.
-/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology Set
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

theorem side_uniform (b : TopBasis) (n : TopOrder) (D T : ℝ) (k : Axis)
    (hc : IsCompact b.K) (hr : ∀ z ∈ b.K, (symbols b.e).RegularAt z)
    (hu : 1 ≤ n.U) :
    ∃ C, 0 ≤ C ∧ UniformEntry b n D T C (sideIndex k) := by
  obtain ⟨C₀,Cs,Cb,h₀,hs,hb,h⟩ := entrance_spatial_side_fine_pair b.e k n.N n.U hc hu hr
  refine ⟨|b.common*(n.N*(n.H*C₀+Cb)) + b.common*(n.N*Cs)|,abs_nonneg _,?_⟩
  intro v hbas ho hv α i ha hi hij
  subst b n
  have r := hv.regular
  have H := h v.q v.t v.d₀ v.g v.x α i v.m v.ε v.M v.L v.G₀ v.A₀ v.H₁
    r.lower r.min r.spacing r.amp r.amp_le r.units r.test r.center hi ha
    r.time r.valid r.inverse r.smooth r.state_smooth r.clock_smooth r.slope_smooth
    r.normalized r.low_jets r.spacing_nonneg (r.spacing_deriv i hij) r.lapse_le
    ((norm_nonneg (v.f.A v.p)).trans r.metric) (v.form_top r)
  change v.topAbs α (v.spatialEntry α i (sideIndex k)) ≤
    (6*v.A₀*(v.testSize*v.S*(v.G₀*(α.count i:ℝ)*‖frozenFineCLM v.normalizedCoeff‖*v.S))) *
      (v.m ^ (-(1/2:ℝ))*(v.H₁*C₀+Cb) + Cs) at H
  have hc₁ := add_nonneg (mul_nonneg r.spacing_nonneg h₀) hb
  have h₁ := v.charge r (s := -(1/2:ℝ)) (by norm_num) (v.block_factor r)
    (mul_nonneg (Nat.cast_nonneg _) hc₁) (mul_le_mul_of_nonneg_right (v.count_top ha i) hc₁)
  have h₂ := v.charge_zero r (v.block_factor r) (mul_nonneg (Nat.cast_nonneg _) hs)
    (mul_le_mul_of_nonneg_right (v.count_top ha i) hs)
  refine H.trans (le_trans ?_ (v.fee_abs r _))
  rw [← fee_add]
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  unfold blockFactor
  ring

theorem spatial_entry_sum (h : d.Regular) (α : Word) (i : Index) :
    d.topAbs α (d.spatialEntry α i normalIndex +
      ∑ k : Axis, d.spatialEntry α i (sideIndex k)) ≤
    d.topAbs α (d.spatialEntry α i normalIndex) +
      ∑ k : Axis, d.topAbs α (d.spatialEntry α i (sideIndex k)) := by
  let Y := d.spatialEntry α i normalIndex
  let Z := fun k : Axis => d.spatialEntry α i (sideIndex k)
  have hh : d.topAbs α (Y + ∑ k, Z k) ≤ d.topAbs α Y + d.topAbs α (∑ k, Z k) := by
    unfold topAbs
    rw [map_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (d.topWeight_nonneg h α)
  exact hh.trans (add_le_add le_rfl (d.abs_pair_sum h α Finset.univ Z))

theorem spatial_uniform (b : TopBasis) (n : TopOrder) (D T : ℝ)
    (hc : IsCompact b.K) (hr : ∀ z ∈ b.K, (symbols b.e).RegularAt z)
    (hu : 1 ≤ n.U) (hn : 23 ≤ n.N) :
    ∃ C, 0 ≤ C ∧ UniformFee b n D T C topSpatial := by
  obtain ⟨C,hC,hN⟩ := normal_uniform b n D T hc hr hu hn
  obtain ⟨C₀,h₀,hS₀⟩ := side_uniform b n D T 0 hc hr hu
  obtain ⟨C₁,h₁,hS₁⟩ := side_uniform b n D T 1 hc hr hu
  have hp := add_nonneg hC (add_nonneg h₀ h₁)
  refine ⟨(spatialLetters.card:ℝ)*(C+(C₀+C₁)),mul_nonneg (Nat.cast_nonneg _) hp,?_⟩
  intro v hb ho hv α ha
  have r := hv.regular
  rw [v.spatial_split r]
  refine (v.abs_pair_sum r α spatialLetters _).trans (v.fee_sum _ r hp ?_ le_rfl)
  intro i hi
  by_cases hmem : i ∈ α
  · have hne := (Finset.mem_erase.mp hi).1
    refine (v.spatial_entry_sum r α i).trans ?_
    rw [← fee_add,← fee_add,Fin.sum_univ_two]
    exact add_le_add (hN v hb ho hv α i ha hmem hne)
      (add_le_add (hS₀ v hb ho hv α i ha hmem hne) (hS₁ v hb ho hv α i ha hmem hne))
  · have hz (j : Index) : v.spatialEntry α i j = 0 := by
      simp [spatialEntry,List.count_eq_zero_of_not_mem hmem]
    simp only [hz,Finset.sum_const_zero,add_zero,topAbs,map_zero,abs_zero,mul_zero]
    exact v.fee_nonneg r hp

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.spatial_uniform
