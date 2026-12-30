import MHDFourCusp.OrderBall
import MHDFourCusp.GeneralFormationUniformTheorem

/-!
# Simultaneous formation with prescribed leading times on the full box
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Comparison (uniform_bounds)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100
variable {I : Family → Set ℝ} {a : Family → ℝ} {i j : Family} {x : ℝ}
variable (l : Layout I a)

/-- Plane events and charts with the same labels, shifts and central time. -/
def Layout.Realizes (s : Schedule) (m N P : ℕ) (d : PlaneBounds) (A ρ δ ε : ℝ) : Prop :=
  ∃ t y x t₀ R G U, PlaneResult 1 (l.datumFamily s) ε ρ d (l.predict s) t y x t₀ R G U ∧
    l.OrderedBall s A m d t x t₀ N P ε ρ δ

/-- Both choices of the fixed component and all target times use the same
regularity thresholds, constants, ball exponent and amplitude threshold. -/
theorem Layout.uniform (m : ℕ) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∀ δ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ s,
          l.Realizes s (max m 16) N P d A ρ δ ε := by
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := formation_uniform m
    (b := fun _ : Schedule => 1) (a := fun _ => a) (τ := targets)
    (fun _ => one_mem_fields) continuous_const l.test_family l.jets l.supported
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,get⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨C,hC,all⟩ := get ρ hρ
  obtain ⟨A,cost⟩ := uniform_bounds hC
  refine ⟨A,cost.large,?_⟩
  intro δ hd
  obtain ⟨r,hr,run⟩ := all (δ/2) (half_pos hd)
  obtain ⟨ε₀,hε₀,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((l.resolve (2*d.C+3) hd).and (Ioo_mem_nhdsGT hr))
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he s
  obtain ⟨margin,he'⟩ := small he
  obtain ⟨t,y,x,t₀,R,G,U,plane,ball⟩ := run ε he' s
  exact ⟨t,y,x,t₀,R,G,U,plane,(margin s).ball hd
    (ball.charts cost one_mem_fields (by omega) he.1 plane.neighborhood)⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.uniform
