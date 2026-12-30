import MHDFourCusp.OrderInitialTest

/-!
# A compact parameter space for both constraints and the full range of target times
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

instance : TopologicalSpace Fixed := ⊥
instance : DiscreteTopology Fixed := ⟨rfl⟩
instance : Finite Fixed := by
  refine Finite.of_surjective (fun t : Bool => if t then Fixed.pressure else .velocity) ?_
  intro b
  cases b
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

/-- Include ties as well as all strict orders. -/
abbrev Schedule := Fixed × (Family → Icc (19/20 : ℝ) (21/20))

def targets (s : Schedule) (i : Family) : ℝ := s.2 i

def request (b : Fixed) (α : Family → ℝ) (ha : ∀ i, Band (α i)) : Schedule :=
  (b,fun i => ⟨α i,ha i⟩)

theorem targets_band (s : Schedule) (i : Family) : Band (targets s i) := (s.2 i).2

theorem targets_continuous (i : Family) : Continuous fun s => targets s i :=
  continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)

theorem schedule_compact : CompactSpace Schedule := inferInstance

theorem axis_continuous (i : Family) :
    Continuous fun s : Schedule => axis s.1 i :=
  (continuous_of_discreteTopology (f := fun b => axis b i)).comp continuous_fst

theorem component_continuous (i : Family) (d : Fixed → ℝ) (u : ℝ) :
    Continuous fun s : Schedule =>
      u + (1/targets s i-1) * d s.1 / axis s.1 i := by
  have h := (continuous_const (y := (1:ℝ))).div (targets_continuous i)
    (fun s => (targets_band s i).pos.ne')
  have c : Continuous fun s : Schedule => d s.1 :=
    (continuous_of_discreteTopology (f := d)).comp continuous_fst
  exact continuous_const.add (((h.sub continuous_const).mul c).div (axis_continuous i)
    (fun s => axis_ne s.1 i))

theorem pressure_continuous (i : Family) :
    Continuous fun s : Schedule => pressure s.1 i (targets s i) :=
  component_continuous i Fixed.dp (i.sign / normalizer i)

theorem velocity_continuous (i : Family) :
    Continuous fun s : Schedule => velocity s.1 i (targets s i) :=
  component_continuous i Fixed.dv (i.branch / normalizer i)

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.targets_band
#print axioms MHDFourCusp.MHD.General.Prescribed.targets_continuous
#print axioms MHDFourCusp.MHD.General.Prescribed.schedule_compact
#print axioms MHDFourCusp.MHD.General.Prescribed.axis_continuous
#print axioms MHDFourCusp.MHD.General.Prescribed.component_continuous
#print axioms MHDFourCusp.MHD.General.Prescribed.pressure_continuous
#print axioms MHDFourCusp.MHD.General.Prescribed.velocity_continuous
