import MHDFourCusp.GeneralEntranceInverse3D

/-!
# Uniform quadratic spacing of the perturbed pressure graph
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

open Cusp.Cartesian
open PressureRows (forward)
open MHDFourCusp.Terminal (graph_coordinates)

open PressureRows (Eigen)


/-- Two extra powers pay for the normalized pressure row. -/
theorem level_precision (hJ : 1 < J) {p₀ : ℕ} (hn : p₀+2 ≤ n) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), levelError J ε n ≤ ε^p₀ := by
  have h₁ := (show ContinuousAt (fun ε : ℝ => J*‖coord p‖*ε) 0 by fun_prop).eventually_lt
    (continuousAt_const (y := (1:ℝ))) (by simp)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,h₁.filter_mono nhdsWithin_le_nhds] with ε he small
  have h := he.1
  have hj := zero_lt_one.trans hJ
  calc
    _ ≤ J*‖coord p‖/ε * ε^(p₀+2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.le he.2.le hn) (by positivity)
    _ = J*‖coord p‖*ε * ε^p₀ := by rw [pow_add]; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) small.le

structure Accurate (B J ε ρ : ℝ) (n : ℕ) : Prop extends LevelCost B J ε ρ n where
  small_amplitude : ε ≤ 1/2
  displacement : levelError J ε n ≤ ε^53

theorem accurate (B : ℝ) (hJ : 1 < J) (hρ : 0 < ρ) (hn : 55 ≤ n) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Accurate B J ε ρ n := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
    level_cost B hJ hρ (show 2 ≤ n by omega),
    level_precision hJ (show 53+2 ≤ n from hn)] with ε h f e
  exact ⟨f,h.2.le,e⟩

def trueCost (B J : ℝ) := 6*quadraticCost B J

theorem Accurate.drift (h : Accurate B J ε ρ n)
    (he : 0 < ε) (hu : u ∈ outerTimes t ε r) : levelError J ε n ≤ ε^2*(t-u) := by
  apply h.displacement.trans
  rw [show 53 = 2+(50+1) by decide,pow_add,pow_succ ε 50]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left h.small_amplitude (pow_pos he 50).le
  linarith only [hu.2,hh]

theorem convert_shape {A G D C : ℝ} (hC : 0 < C)
    (P : A/C ≤ G ∧ G ≤ C*A) (H : G/2 < D) (H' : D < 2*G)
    {L : ℝ} (hL : L ≤ 3*A) (hA : A ≤ 3*L) :
    L/(6*C) ≤ D ∧ D ≤ 6*C*L := by
  have lower := (div_le_iff₀ hC).mp P.1
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hL,lower,mul_le_mul_of_nonneg_right H.le hC.le]
  · linarith only [H',P.2,mul_le_mul_of_nonneg_left hA hC.le]

variable (h : Prepared c i b ε w r ρ B J t a x d R U z V N k n)
include h

theorem Prepared.actual_spacing (hk : 2 ≤ k) (fee : Accurate B J ε ρ n)
    (hu : u ∈ outerTimes t ε r) (hl : |l| < ρ/2) (θ : FullCover.Angles)
    (E : Eigen) (signed : E.ℓ = Pressure.row (ε*gauge i b)) :
    let f := sectionChart i b ε a r ρ d U z V E
    let A := ε*(t-u)+l^2
    A/trueCost B J ≤ f.J (event u l θ) ∧ f.J (event u l θ) ≤ trueCost B J*A := by
  let m := oldMark i b ε a r ρ d U z V θ u l
  have old := h.locate hu hl.le θ
  have he : ε ∈ Ioc (0:ℝ) 1 := ⟨h.inlet.band.amplitude,h.fee.unit⟩
  have hm : |m| < pressureWidth J r := old.1.trans h.width.2
  have hq := inside_time he.1 hu hm
  have short : t-u ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr hq.1.2,by linarith only [hu.1,h.short]⟩
  have comp := h.inlet.quadratic he.2 hq short.2
  have inv := h.inverse hk hu hl θ E signed
  have dist : |m-l| ≤ ε^2*(t-u) := old.2.2.1.trans (fee.drift he.1 hu)
  apply convert_shape h.inlet.cost_pos comp inv.lower inv.upper
  · have price := abs_sub_le l m 0
    rw [sub_zero,sub_zero,abs_sub_comm l] at price
    have sq := compare_square (M := 1) (a := m) (y := l) he short (by linarith only [price,dist])
    norm_num at sq
    exact sq
  · have price := abs_sub_le m l 0
    rw [sub_zero,sub_zero] at price
    have sq := compare_square (M := 1) (a := l) (y := m) he short (by linarith only [price,dist])
    norm_num at sq
    exact sq

theorem Prepared.entry : t-ε^50 ∈ outerTimes t ε r :=
  ⟨sub_lt_sub_left h.inlet.room _,sub_lt_sub_left (half_lt_self (pow_pos h.inlet.band.amplitude 50)) _⟩

theorem Prepared.first_spacing (hk : 2 ≤ k) (fee : Accurate B J ε ρ n)
    (hl : |l| < ρ/2) (θ : FullCover.Angles)
    (E : Eigen) (signed : E.ℓ = Pressure.row (ε*gauge i b)) :
    let f := sectionChart i b ε a r ρ d U z V E
    (ε^51+l^2)/trueCost B J ≤ f.J (event (t-ε^50) l θ) ∧
    f.J (event (t-ε^50) l θ) ≤ trueCost B J*(ε^51+l^2) := by
  have h₁ := h.actual_spacing hk fee h.entry hl θ E signed
  dsimp only at h₁
  rw [sub_sub_cancel,← pow_succ'] at h₁
  exact h₁

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.level_precision
#print axioms MHDFourCusp.MHD.General.accurate
#print axioms MHDFourCusp.MHD.General.Accurate.drift
#print axioms MHDFourCusp.MHD.General.convert_shape
#print axioms MHDFourCusp.MHD.General.Prepared.actual_spacing
#print axioms MHDFourCusp.MHD.General.Prepared.entry
#print axioms MHDFourCusp.MHD.General.Prepared.first_spacing
