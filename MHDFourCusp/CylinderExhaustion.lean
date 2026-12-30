import MHDFourCusp.CylinderBounds
import MHDFourCusp.GraphTrace

/-!
# Exhaustion of the periodic cylinder

Uniform integral bounds over bounded cells imply integrability
on the full cylinder. This step precedes the passage to a limit
in the real-valued integrals.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open scoped ContDiff

variable {L M H θ : ℝ} {z : Space} {f : Space → ℝ}

theorem exhaust : (⋃ n : ℕ, cell n) = cylinder := by
  refine Subset.antisymm (iUnion_subset fun _ => cell_subset _) ?_
  intro z hz
  obtain ⟨n,hn⟩ := exists_nat_ge |z 0|
  exact mem_iUnion.mpr ⟨n,mem_cell.mpr ⟨hn,hz⟩⟩

theorem measurable_cylinder : MeasurableSet cylinder := by
  rw [← exhaust]
  exact MeasurableSet.iUnion fun _ => measurableSet_Icc

theorem exhaust_bound (hc : ContinuousOn f cylinder) (hn : ∀ z ∈ cylinder, 0 ≤ f z)
    (h : ∀ L ≥ (0:ℝ), (∫ z in cell L, f z) ≤ M) :
    IntegrableOn f cylinder ∧ (∫ z in cylinder, f z) ≤ M := by
  have h₁ : Monotone (fun n : ℕ => cell n) :=
    fun _ _ ha => cells (Nat.cast_le.mpr ha)
  have h₂ : ∫⁻ z in cylinder, ENNReal.ofReal (f z) ≤ ENNReal.ofReal M := by
    rw [← exhaust,setLIntegral_iUnion_of_directed _ h₁.directed_le]
    apply iSup_le
    intro n
    have hi : IntegrableOn f (cell n) := (hc.mono (cell_subset n)).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Icc (fun _ hz => hn _ (cell_subset n hz)))]
    exact ENNReal.ofReal_le_ofReal (h n (by positivity))
  have hf : IntegrableOn f cylinder :=
    ⟨hc.aestronglyMeasurable measurable_cylinder,
      (hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurable_cylinder hn)).mpr
          (h₂.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hf,?_⟩
  have hl := tendsto_setIntegral_of_monotone (fun n : ℕ => (measurableSet_Icc :
    MeasurableSet (cell n))) h₁ (show IntegrableOn f (⋃ n : ℕ, cell n) by rwa [exhaust])
  erw [exhaust] at hl
  exact le_of_tendsto hl (Eventually.of_forall fun n => h n (by positivity))

def cutoff (H y : ℝ) := Real.smoothTransition (H+1-y) * Real.smoothTransition (H+1+y)

def tube (h : 0 ≤ H) (ht : 0 ≤ θ) : Box where
  start := 0
  stop := θ
  lo := bottom (H+1)
  hi := top (H+1)
  χ := cutoff H
  time := ht
  sides := ordered (by linarith)
  period := by intro i; rw [bottom_y,top_y]; positivity
  smooth := by
    unfold cutoff
    exact (transition.comp (contDiff_const.sub contDiff_id)).mul
      (transition.comp (contDiff_const.add contDiff_id))
  left := by simp [cutoff]; right; linarith
  right := by simp [cutoff]

theorem tube_section (h : 0 ≤ H) (ht : θ ∈ Icc (0:ℝ) 1) :
    Section (tube h ht.1) H := by
  refine ⟨rfl,ht.2,?_⟩
  intro y hy
  change cutoff H y = 1
  rw [abs_lt] at hy
  rw [cutoff,Real.smoothTransition.one_of_one_le (by linarith only [hy.2]),
    Real.smoothTransition.one_of_one_le (by linarith only [hy.1]),one_mul]

theorem tube_shift (h : 0 ≤ H) (ht : 0 ≤ θ) (i : Fin 2) :
    (tube h ht).shift i = (2*Real.pi) • vec (.y i) := by simp [Box.shift,tube]

end MHDFourCusp.MHD.CartesianEnergy
end
