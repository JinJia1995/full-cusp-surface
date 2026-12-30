import MHDFourCusp.PressureVolume
import LowCollar

/-!
# Coefficients of the three fluxes on the regular collars

The geometric flux occurs in two sums in the reference estimates.
Here the highest order flux is taken in absolute value before these
sums are combined. We therefore bound the geometric flux separately.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph)
open StripNorm (UniformTest topWords lowPower)
open scoped ContDiff
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν j P B : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
open StripNorm (collarPair lowerCollarPair lowerPair)
open Cusp.Column Geometric

def geometryPair (c : PressureEnergy.Coeff) (A : LocalEnergy.Form State) (v : Q) :=
  GeoFlux.flux c A (StripNorm.column v) .a

theorem geometry_pair_smooth {e : PressureRows.Eigen} {w : Q × Q}
    (hb : (symbols e).RegularAt w.1) (hs : ContDiffAt ℝ 1 Top.form w.1) :
    ContDiffAt ℝ 1 (fun p : Q × Q =>
      geometryPair ((symbols e).coeff p.1) (Top.form p.1) p.2) w := by
  let X := fun _ : Unit => (0 : Q × Q)
  let f := fun p : Q × Q => p.1
  let d := fun p : Q × Q => p.1 - p.2
  have hf : ContDiff ℝ ∞ f := contDiff_fst
  have hd : ContDiff ℝ ∞ d := contDiff_fst.sub contDiff_snd
  have he : StripNorm.chartGeoFlux X f d (symbols e) Top.form [] .a =
      fun p : Q × Q => geometryPair ((symbols e).coeff p.1) (Top.form p.1) p.2 := by
    funext p
    change geometryPair ((symbols e).coeff p.1) (Top.form p.1) (p.1 - (p.1 - p.2)) = _
    rw [sub_sub_cancel]
  rw [← he]
  exact StripNorm.chartGeoFlux_smooth X [] .a hf hd hb hs

theorem geometry_pair_smul (c : PressureEnergy.Coeff) (A : LocalEnergy.Form State)
    (u : Q) (a : ℝ) : geometryPair c A (a • u) = a ^ 2 * geometryPair c A u := by
  have hy (i : Fin 2) :
      c.Y (StripNorm.column (a • u)) i = a • c.Y (StripNorm.column u) i := by
    simp only [Coeff.Y,StripNorm.column,Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,
      smul_eq_mul,mul_smul,smul_sub]
  have hz : c.Z (StripNorm.column (a • u)) = a • c.Z (StripNorm.column u) := by
    simp only [Coeff.Z,hy,map_smul,← Finset.smul_sum,smul_add]
    simp only [StripNorm.column,Prod.smul_snd,Prod.smul_fst,map_smul]
  have hm (v w : State) : A (a • v) (a • w) = a^2 * A v w := by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have hl : lowerPair c A (a • u) 0 .a = a ^ 2 * lowerPair c A u 0 .a := by
    simp only [lowerPair, zero_smul, sub_zero, TransportFlux.square, hy, hz,
      map_smul c.M, hm, ← Finset.mul_sum]
    ring
  have h := StripNorm.lowerCollarPair_smul c A 0 u a
  rw [lowerCollarPair,lowerCollarPair,hl,mul_add] at h
  exact add_left_cancel h

variable {e : PressureRows.Eigen}

theorem geometry_uniform (hc : IsCompact K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 Top.form z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ v : Q,
      |geometryPair ((symbols e).coeff z) (Top.form z) v| ≤ C * ‖v‖^2 := by
  let f := fun p : Q × Q => geometryPair ((symbols e).coeff p.1) (Top.form p.1) p.2
  have hf : ContinuousOn f (K ×ˢ Metric.closedBall 0 1) :=
    fun p hp => (geometry_pair_smooth (w := p) (hr _ hp.1)
      (hs _ hp.1)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hf
  refine ⟨max 0 C, le_max_left _ _, fun z hz v => ?_⟩
  refine StripNorm.quadratic_ball_bound _
    (geometry_pair_smul ((symbols e).coeff z) (Top.form z)) ?_ v
  intro w hw
  rw [← Real.norm_eq_abs]
  exact (hC (z,w) ⟨hz,hw⟩).trans (le_max_right _ _)

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
