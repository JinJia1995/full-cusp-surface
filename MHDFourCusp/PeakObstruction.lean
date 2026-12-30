import MHDFourCusp.PeakSuccessive

/-!
# Pointwise consequences of velocities below the two physical scales
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

open Comparison (CompleteSlice ChartBall RoofResult IncomingSurface regularSlice Expansion)
open FullBoundary (Development)
open FullAtlas (event)
open CartesianEnergy.Sobolev (H representative embed surface)
open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200

open Prescribed (Rank)
open Family (leftFast leftSlow rightSlow rightFast)

variable {T : SurfaceData} {y : Family → FullCover.Angles} {U : ℝ → ℝ}
    {ε η δ h : ℝ} {r : Rank}

def Obstruction (U : ℝ → ℝ) (ε η h : ℝ) (T : SurfaceData) : Prop :=
  (∀ i z, |T i z - prediction U ε i| < h) ∧
  (∀ y, |defect T y| < h) ∧
  (∀ r y, Successive r h T y → Ten r) ∧
  (Small 2 (η*ε^2) (ε • U) →
    (∀ z w, |T rightFast w - T leftFast z| < h ∧ |T rightSlow w - T leftSlow z| < h) ∧
    ∀ r y, ¬Successive r h T y)

theorem Small.cancel {t : ℝ} (a : Small 2 (ε*t) (ε • U)) (hu : ContDiff ℝ ∞ U)
    (he : 0 < ε) : Small 2 t U := by
  intro k hk x
  have b := a k hk x
  rw [iteratedDeriv_const_smul (contDiff_infty.mp hu k).contDiffAt,
    smul_eq_mul,abs_mul,abs_of_pos he] at b
  exact lt_of_mul_lt_mul_left b he.le

theorem Small.weaken (a : Small 2 (η*ε^2) U) (hp : 0 < η) (he : ε ∈ Ioc (0:ℝ) 1) :
    Small 2 (η*ε*Real.sqrt ε) U := by
  have b : ε ≤ Real.sqrt ε := by
    rw [Real.le_sqrt he.1.le he.1.le,sq]
    exact mul_le_of_le_one_right he.1.le he.2
  intro k hk x
  exact (a k hk x).trans_le (by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left b (mul_pos hp he.1).le)

theorem NearTimes.obstruction (p : NearTimes U ε η δ T) (hu : ContDiff ℝ ∞ U) (he : 0 < ε)
    (hd : 0 < δ) (size : 4*δ < h) (frac : 2*δ/fast b₀ + 2*δ/slow b₀ < h) :
    Obstruction U ε η h T := by
  have pos : 0 < h := by linarith
  refine ⟨fun i z => (p.1 i z).trans (by linarith),fun y => (p.relation y).trans frac,
    fun _ _ a => p.listed a pos (by linarith),?_⟩
  intro low
  rw [show η*ε^2 = ε*(η*ε) by ring] at low
  have b := low.cancel hu he
  have f (z w) := (p.opposites b fast_shift z w).trans size
  exact ⟨fun z w => ⟨f z w,(p.opposites b slow_shift z w).trans size⟩,
    fun _ _ a => a.excludes pos (f _ _)⟩

theorem defect_size (pos : 0 < h) :
    ∃ δ > (0:ℝ), 4*δ < h ∧ 2*δ/fast b₀ + 2*δ/slow b₀ < h := by
  have a : Continuous (fun t : ℝ => 4*t) := by fun_prop
  have b : Continuous (fun t : ℝ => 2*t/fast b₀ + 2*t/slow b₀) := by fun_prop
  have g : ∀ᶠ t in 𝓝 (0:ℝ), 4*t < h ∧ 2*t/fast b₀ + 2*t/slow b₀ < h :=
    (a.continuousAt.eventually_lt continuousAt_const (by simpa using pos)).and
      (b.continuousAt.eventually_lt continuousAt_const (by simpa using pos))
  obtain ⟨e,he,_,ok⟩ := right_interval g
  exact ⟨_,he,ok e ⟨he.le,le_rfl⟩⟩

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Small.cancel
#print axioms MHDFourCusp.MHD.General.OnePeak.Small.weaken
#print axioms MHDFourCusp.MHD.General.OnePeak.NearTimes.obstruction
#print axioms MHDFourCusp.MHD.General.OnePeak.defect_size
