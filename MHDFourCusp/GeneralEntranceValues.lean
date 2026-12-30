import MHDFourCusp.GeneralEntranceRead

/-!
# Monotone pressure values over each transverse slice
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}

variable {m : ℝ} {q : Point}

open Cusp FullBoundary FullAtlas Regional
open CartesianEnergy (clock)
open PressureRows (db)
open Divergence (Field)
open Comparison (NearFaces Cylinder)
open MHDFourCusp.Terminal (LevelMap)
variable {V : Field} {k n : ℕ} {θ : FullCover.Angles}

open PressureRows (pressureX jetAt)


structure LevelCost (B J ε ρ : ℝ) (n : ℕ) : Prop where
  unit : ε ≤ 1
  small : levelError J ε n < ρ/2
  fee : (2*quadraticCost B J) * levelError J ε n < 1/2

theorem level_cost (B : ℝ) (hJ : 1 < J) (hρ : 0 < ρ) (hn : 2 ≤ n) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), LevelCost B J ε ρ n := by
  have h₁ := (show ContinuousAt (fun ε : ℝ => J*‖coord p‖*ε) 0 by fun_prop).eventually_lt
    (continuousAt_const (y := ρ/2)) (by simpa using half_pos hρ)
  have h₂ := (show ContinuousAt (fun ε : ℝ =>
      (2*quadraticCost B J)*(J*‖coord p‖*ε)) 0 by fun_prop).eventually_lt
    (continuousAt_const (y := (1:ℝ)/2)) (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds] with ε he h₁ h₂
  have h := he.1
  have hj := zero_lt_one.trans hJ
  have bound : levelError J ε n ≤ J*‖coord p‖*ε := by
    unfold levelError
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h.le he.2.le hn) (by positivity : 0 ≤ J*‖coord p‖/ε)).trans_eq
    field_simp
    ring
  exact ⟨he.2.le,bound.trans_lt h₁,(mul_le_mul_of_nonneg_left bound
    (by unfold quadraticCost; positivity : 0 ≤ 2*quadraticCost B J)).trans_lt h₂⟩

/-- A comparison in physical space on a strip chosen before the perturbation. -/
structure Prepared (c : PlaneBounds) (i : Family) (b ε w r ρ B J t a x : ℝ)
    (d : Localization.Profile) (R : ℝ → ℝ) (U : Profile) (z : State) (V : Field)
    (N k n : ℕ) : Prop where
  inlet : Inlet c i b ε w r B J t a x d R U z N
  order : 1 ≤ k
  work : Plateau k n ε c.W t x U V
  short : r ≤ 1
  width : ρ ∈ Ioo 0 (pressureWidth J r)
  fee : LevelCost B J ε ρ n

variable (h : Prepared c i b ε w r ρ B J t a x d R U z V N k n)
include h

theorem Prepared.unit : ρ ≤ 1 := by
  have hj := h.inlet.cost.one
  apply h.width.2.le.trans
  rw [pressureWidth,div_le_iff₀ (by linarith)]
  linarith only [hj,h.short]

theorem Prepared.bounded (hu : u ∈ outerTimes t ε r) (hm : |m| ≤ ρ) :
    planeGap i b ε a r d U z (u,m) ≤ 2*quadraticCost B J := by
  have hq := inside_time h.inlet.band.amplitude hu (hm.trans_lt h.width.2)
  have short : t-u ≤ 1 := by linarith only [hu.1,h.short]
  apply (h.inlet.quadratic h.fee.unit hq short).2.trans
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ h.inlet.cost_pos.le
  have h₁ := mul_le_mul h.fee.unit short (sub_nonneg.mpr hq.1.2.le) zero_le_one
  have h₂ := pow_le_pow_left₀ (abs_nonneg m) (hm.trans h.unit) 2
  rw [sq_abs] at h₂
  change ε*(t-u)+m^2 ≤ 2
  linarith only [h₁,h₂]

theorem Prepared.change (hu : u ∈ outerTimes t ε r) (hm : |m| ≤ ρ) (θ : FullCover.Angles) :
    let X := surfacePoint i b ε a r d U z θ (u,m)
    let G := planeGap i b ε a r d U z (u,m)
    G*gradient i b ε V X ∈ Ioo (1/2:ℝ) 2 := by
  intro X G
  have hp := h.inlet.band.amplitude
  have hj := zero_lt_one.trans h.inlet.cost.one
  have err : 0 ≤ levelError J ε n := by unfold levelError; positivity
  have fee : |G*gradient i b ε V X-1| < 1/2 :=
    (h.inlet.read_level h.order h.work hu (hm.trans_lt h.width.2) θ).2.2.trans_lt
      ((mul_le_mul_of_nonneg_right (h.bounded hu hm) err).trans_lt h.fee.fee)
  rw [abs_lt] at fee
  constructor <;> linarith only [fee.1,fee.2]

theorem Prepared.levels (hu : u ∈ outerTimes t ε r) (θ : FullCover.Angles) :
    LevelMap (physicalLevel i b ε a r d U z V θ u) ρ (levelError J ε n) := by
  refine ⟨h.width.1,h.fee.small,?_,?_⟩
  · exact fun _ hm => (h.inlet.read_level h.order h.work hu (hm.trans_lt h.width.2) θ).1
  · exact fun _ hm => ⟨_,h.change hu hm θ,
      (h.inlet.read_level h.order h.work hu (hm.trans_lt h.width.2) θ).2.1⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.level_cost
#print axioms MHDFourCusp.MHD.General.Prepared.unit
#print axioms MHDFourCusp.MHD.General.Prepared.bounded
#print axioms MHDFourCusp.MHD.General.Prepared.change
#print axioms MHDFourCusp.MHD.General.Prepared.levels
