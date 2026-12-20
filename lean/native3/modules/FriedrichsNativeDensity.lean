import FriedrichsNativeSlice
import FriedrichsPatchedSixEnergy
import SmoothResult

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain Cusp.Cartesian Cusp.Reg Cusp.SimpleWave Cusp.Entry
open scoped ContDiff
noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
variable {R : ℝ} (hr : 0 < R) (period : Fin 2 → ℝ) (hp : ∀ i, 0 < period i)
variable [Fact (0 < period 0)] [Fact (0 < period 1)]

def cellPoint (z : ℝ × Icc (lower R) (upper R period)) : Point 2 :=
  ![z.1,z.2.val 1,z.2.val 2]

omit [Fact (0 < period 0)] [Fact (0 < period 1)] in
theorem cylinder_eq_nativeJoin (s : ℝ) (z : ℝ × Icc (lower R) (upper R period)) :
    (axes hr period hp).cylinder s z = nativeJoin s (cellPoint period z) := by
  rw [nativeJoin_spatial]
  funext j
  cases j with
  | none =>
    have hh := ((axes hr period hp).cylinder_coord s z).1
    simpa [time,e] using hh
  | some i =>
    fin_cases i
    · have hh := ((axes hr period hp).cylinder_coord s z).2
      simpa [longitudinal,e,cellPoint] using hh
    · simp [Axes.cylinder,Axes.labelLine,Axes.point,Axes.origin,e,cellPoint]
    · simp [Axes.cylinder,Axes.labelLine,Axes.point,Axes.origin,e,cellPoint]

omit [Fact (0 < period 0)] [Fact (0 < period 1)] in
theorem cover3_cellPoint (z : ℝ × Icc (lower R) (upper R period)) :
    cover3 (cellPoint period z) = repoCellToCylinder period z :=
  rfl

omit [SecondCountableTopology E] in
private theorem native_density_from_slice_aux (N : ℕ) (g b : Space 2 → E)
    (hg : ContDiff ℝ ∞ g) (hb : ContDiff ℝ ∞ b) (s : ℝ)
    (u : Cylinder3 (period 0) (period 1) → E)
    (hu : u ∘ cover3 = fun x => g (nativeJoin s x) - b (nativeJoin s x)) :
    (fun z => spatialDensity e (none : Index 2) N g b ((axes hr period hp).cylinder s z)) =
      fun z => ∑ α ∈ StripNorm.words (Fin 3) (N+1),
        ‖cylinderJet ax α u (repoCellToCylinder period z)‖^2 := by
  funext z
  rw [cylinder_eq_nativeJoin hr period hp]
  change (∑ α ∈ Cell.spatialWords (none : Index 2) (N+1),
    ‖mixed e α g (nativeJoin s (cellPoint period z)) - mixed e α b (nativeJoin s (cellPoint period z))‖^2) = _
  have hh (α : List (Fin 3)) :
      cylinderJet ax α u (repoCellToCylinder period z) =
        mixed e (α.map some) g (nativeJoin s (cellPoint period z)) -
          mixed e (α.map some) b (nativeJoin s (cellPoint period z)) := by
    rw [← cover3_cellPoint, cylinderJet_cover3,hu,
      show (fun x => g (nativeJoin s x) - b (nativeJoin s x)) =
        (fun x => g (nativeJoin s x)) - (fun x => b (nativeJoin s x)) from rfl,
      Cusp.Chain.mixed_sub ax α (native_slice_smooth g hg s) (native_slice_smooth b hb s)]
    simp only [Pi.sub_apply,native_slice_mixed g hg,native_slice_mixed b hb]
  calc
    _ = ∑ α ∈ Cell.spatialWords (none : Index 2) (N+1),
        ‖cylinderJet ax (α.filterMap id) u (repoCellToCylinder period z)‖^2 := by
      apply Finset.sum_congr rfl
      intro α hα
      obtain ⟨β,_,rfl⟩ := spatial_letters (N+1) α hα
      simp only [List.filterMap_map,Function.id_comp,List.filterMap_some,hh]
    _ = ∑ α ∈ StripNorm.words (Fin 3) (N+1),
        ‖cylinderJet ax α u (repoCellToCylinder period z)‖^2 :=
      spatial_sum 2 (N+1) (fun α => ‖cylinderJet ax α u (repoCellToCylinder period z)‖^2)


omit [SecondCountableTopology E] in
theorem native_density_from_slice (g b : Space 2 → E)
    (hg : ContDiff ℝ ∞ g) (hb : ContDiff ℝ ∞ b) (s : ℝ)
    (u : Cylinder3 (period 0) (period 1) → E)
    (hu : u ∘ cover3 = fun x => g (nativeJoin s x) - b (nativeJoin s x)) :
    (fun z => spatialDensity e (none : Index 2) 5 g b ((axes hr period hp).cylinder s z)) =
      trueSixDensity u ∘ repoCellToCylinder period := by
  refine (native_density_from_slice_aux hr period hp 5 g b hg hb s u hu).trans ?_
  unfold Function.comp trueSixDensity
  exact congrArg (fun N : ℕ => fun z : ℝ × Icc (lower R) (upper R period) =>
    ∑ α ∈ StripNorm.words (Fin 3) N, ‖cylinderJet ax α u (repoCellToCylinder period z)‖^2)
    (show 5+1 = 6 from rfl)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.native_density_from_slice

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain Cusp.Cartesian Cusp.Reg Cusp.SimpleWave Cusp.Entry
open scoped ContDiff
noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
variable {R : ℝ} (hr : 0 < R) (period : Fin 2 → ℝ) (hp : ∀ i, 0 < period i)
variable [Fact (0 < period 0)] [Fact (0 < period 1)]

private theorem measurePreserving_integral_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {F : X → Y} (hF : MeasurePreserving F μ ν) (u : Y → ℝ)
    (hu : AEStronglyMeasurable u ν) : integral μ (u ∘ F) = integral ν u := by
  have hm : AEStronglyMeasurable u (Measure.map F μ) := hF.map_eq.symm ▸ hu
  exact (integral_map hF.measurable.aemeasurable hm).symm.trans (congrArg (fun m => integral m u) hF.map_eq)

omit [SecondCountableTopology E] in
theorem native_density_integral_from_slice (g b : Space 2 → E)
    (hg : ContDiff ℝ ∞ g) (hb : ContDiff ℝ ∞ b) (s : ℝ)
    (u : Cylinder3 (period 0) (period 1) → E)
    (hu : u ∘ cover3 = fun x => g (nativeJoin s x) - b (nativeJoin s x)) :
    let F := fun z => spatialDensity e (none : Index 2) (5)
      g b ((axes hr period hp).cylinder s z)
    (Integrable F (cylinderVolume hr period hp) ↔ Integrable (trueSixDensity u)) ∧
    (∫ z, F z ∂cylinderVolume hr period hp) = ∫ x, trueSixDensity u x := by
  have hU : ContDiff ℝ ∞ (u ∘ cover3) := hu ▸ ((native_slice_smooth g hg s).sub (native_slice_smooth b hb s))
  have hMeas : AEStronglyMeasurable (trueSixDensity u) volume := by
    apply Continuous.aestronglyMeasurable
    exact continuous_finset_sum _ (fun β _ => ((continuous_of_continuous_cylinder_lift _
      (cylinderJet_comp_cover_smooth ax β u hU).continuous).norm).pow _)
  dsimp only
  rw [native_density_from_slice hr period hp g b hg hb s u hu]
  have hMP := repo_cell_measurePreserving hr period hp
  exact ⟨hMP.integrable_comp hMeas, measurePreserving_integral_eq hMP _ hMeas⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.native_density_integral_from_slice
