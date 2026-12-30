import MHDFourCusp.GeneralEntranceInputs
import MHDFourCusp.TiltedMassRegularity
import MHDFourCusp.TiltedJointPackedLast
import MHDFourCusp.TiltedMaterialShrinkBox

/-!
# The uncut mass decreases when the geometry unit is reduced
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open FullCover (Angles Slope)
open PressureRows (Chart Eigen Axis)
open PressureEnergy (Box event Space)
open Divergence (dt)
open Fiber (uniformClockCost torusProfile torusProfile_smooth entranceClock_smooth entranceClock_zero
  torus_clock_jet_uniform torus_clock_jet_uniform_of_pos)
open General.Entry.Sample (Static FaceJets)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open LowerMatrix (normalized normalized_smooth)
open Cut (canonicalCut entryBox)
open scoped ContDiff

variable {B b : Box} {q f : Chart} {e : Eigen} {K : Set Q}
    {η D r A M H E Y ρ T L V B₀ G L₁ H₁ c Λ ν₀ Δ d : ℝ} {N j : ℕ}
    {cut : ℝ → ℝ} {v : Slope}

open Recovery.Product (pulledPositionJet pulledScaledDensity pulledScaledRaw)
open MeasureTheory
open SmallDensity (scaled)
variable {ε s m : ℝ} {F : Point → Point}

theorem density_unit_le (he : 0 ≤ ε) (h : ε ≤ η) (w : Q) (p : ℝ)
    {J : ℝ} (hj : 0 ≤ J) (N n : ℕ) :
    StripNorm.density N n J (scaled ε w) p ≤ StripNorm.density N n J (scaled η w) p := by
  have g : (ε*w.2.1.1)^2 ≤ (η*w.2.1.1)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he h 2) (sq_nonneg _)
  have a : Equivalence.sq (ε • w.2.1.2) ≤ Equivalence.sq (η • w.2.1.2) := by
    apply Finset.sum_le_sum
    intro j _
    rw [Pi.smul_apply,Pi.smul_apply,norm_smul,norm_smul,Real.norm_of_nonneg he,
      Real.norm_of_nonneg (he.trans h)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h (norm_nonneg _)) _
  unfold StripNorm.density StripNorm.base
  refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl g) a) le_rfl) ?_
  split_ifs
  · exact div_le_div_of_nonneg_right a hj
  · exact le_rfl

theorem pulled_unit_le (he : 0 ≤ ε) (h : ε ≤ η) {x : Point}
    (hj : 0 ≤ q.J (F x)) (hm : 0 ≤ m) :
    pulledScaledDensity q F ε N m x ≤ pulledScaledDensity q F η N m x := by
  exact Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left
    (density_unit_le he h _ _ hj _ _) (Real.rpow_nonneg hm _)

theorem paid_smaller (he : 0 ≤ ε) (h : ε ≤ η)
    (hF : ∀ z : Cell b, ContDiffAt ℝ ∞ F (event s z))
    (hS : ∀ z : Cell b, Smooth q (F (event s z)))
    (paid : PaidSlice b.lo b.hi (Cartesian.spatial 2) Cartesian.e none (state q ∘ F)
      (pulledPositionJet q F) N η E s) :
    PaidSlice b.lo b.hi (Cartesian.spatial 2) Cartesian.e none (state q ∘ F)
      (pulledPositionJet q F) N ε E s := by
  let m := cutMinimum b (q.J ∘ F) s
  let d := fun v (z : Cell b) => pulledScaledDensity q F v N m (event s z)
  let ν := Cusp.Cell.cellVolume b.lo b.hi
  have hm : 0 ≤ m := le_csInf
    ⟨_,(⟨b.lo,left_mem_Icc.mpr b.sides⟩ : Cell b),rfl⟩
    (by rintro _ ⟨z,rfl⟩; exact (hS z).valid.positive.le)
  have low : Integrable (d ε) ν := (affine_cut_density_integrable b q F s ε m N hF hS).1
  have high : Integrable (d η) ν := paid.1
  have cmp : ∀ z, d ε z ≤ d η z :=
    fun z => pulled_unit_le he h (hS z).valid.positive.le hm
  exact ⟨low,(integral_mono low high cmp).trans paid.2⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.density_unit_le
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.pulled_unit_le
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.paid_smaller
