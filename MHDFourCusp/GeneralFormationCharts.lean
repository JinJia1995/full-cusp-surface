import MHDFourCusp.GeneralPhysicalChartBall
import MHDFourCusp.GeneralPhysicalExample
import MHDFourCusp.GeneralFormationUniformTheorem

/-!
# Cauchy data giving the physical pressure charts of all four families
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Comparison (ChartBall uniform_bounds)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 1100

private theorem charts_from_test (m : ℕ) {b : ℝ} {φ : ℝ → State} {a τ : Family → ℝ}
    (hb : b ∈ fields) (hm : InitialTest (background b) φ a τ) :
    let d₀ := timingData hb hm
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∃ t y x l R G U,
          PlaneResult b φ ε ρ d d₀ t y x l R G U ∧
          ChartBall A (max m 16) d d₀ t x l N P b ε ρ φ
            (fun i j => rate b φ j < rate b φ i ∨
              (rate b φ i = rate b φ j ∧ (d₀ i).σ < (d₀ j).σ)) := by
  intro d₀
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := formation_theorem m hb hm
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,get⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨C,hC,ε₀,hε₀,run⟩ := get ρ hρ
  obtain ⟨A,cost⟩ := uniform_bounds hC
  refine ⟨A,cost.large,ε₀,hε₀,?_⟩
  intro ε he
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := run ε he
  exact ⟨t,y,x,l,R,G,U,plane,ball.charts cost hb (by omega) he.1 plane.neighborhood⟩

/-- Formation from the four compression minima with one physical chart
for every family and all three asymptotics on each ray. -/
theorem charts_from_minima (m : ℕ) {b : ℝ} {φ : ℝ → State} {a : Family → ℝ}
    (hb : 0 < b ∧ 1 ≤ b^2 ∧ b^2 ≤ 21/20) (hφ : PlaneProfile φ)
    (hk : ∀ i, 0 < rate b φ i)
    (hm : ∀ i x, x ≠ a i →
      compression (background b) φ i (a i) < compression (background b) φ i x)
    (hcurv : ∀ i, 0 < deriv (deriv (compression (background b) φ i)) (a i))
    (hgap : ∀ i j, i ≠ j →
      2*|arrival b φ i-arrival b φ j| < |c b i*arrival b φ i-c b j*arrival b φ j|) :
    let h := mem_fields.mpr hb
    let d₀ := timingData h (test h hφ hk hm hcurv hgap)
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∃ t y x l R G U,
          PlaneResult b φ ε ρ d d₀ t y x l R G U ∧
          ChartBall A (max m 16) d d₀ t x l N P b ε ρ φ
            (fun i j => rate b φ j < rate b φ i ∨
              (rate b φ i = rate b φ j ∧ (d₀ i).σ < (d₀ j).σ)) := by
  intro h d₀
  exact charts_from_test m h (test h hφ hk hm hcurv hgap)

/-- The strict order of the fixed example with the same chart refinement. -/
theorem charts_example (m : ℕ) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∃ t y x l R G U,
          PlaneResult 1 profile ε ρ d Linearized.timingData t y x l R G U ∧
          ChartBall A (max m 16) d Linearized.timingData t x l N P 1 ε ρ profile
            (fun i j => j.index < i.index) := by
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := charts_from_test m one_mem_fields example_test
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,get⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,ε₀,hε₀,run⟩ := get ρ hρ
  refine ⟨A,hA,ε₀,hε₀,?_⟩
  intro ε he
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := run ε he
  have eq := funext timingData_one
  rw [eq] at plane ball
  have order : (fun i j => rate 1 profile j < rate 1 profile i ∨
      (rate 1 profile i = rate 1 profile j ∧
        (Linearized.timingData i).σ < (Linearized.timingData j).σ)) =
      (fun i j => j.index < i.index) :=
    funext fun i => funext fun j => propext (example_order (fun a => (Linearized.timingData a).σ) i j)
  rw [order] at ball
  exact ⟨t,y,x,l,R,G,U,plane,ball⟩

/-- The branches, order threshold and common estimates are uniform on
the compact parameter space. The comparison gap is chosen after A. -/
theorem charts_uniform (m : ℕ) {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {b : I → ℝ} {φ : I → ℝ → State} {a : I → Family → ℝ} {D : ℝ}
    (hb : ∀ s, 0 < b s ∧ 1 ≤ (b s)^2 ∧ (b s)^2 ≤ 21/20) (hc : Continuous b)
    (hφ : ∀ s, PlaneProfile (φ s)) (hf : ∀ n, Continuous (jet hφ n))
    (hs : ∀ s y, D < |y| → φ s y = 0) (hk : ∀ s i, 0 < rate (b s) (φ s) i)
    (hm : ∀ s i x, x ≠ a s i →
      compression (background (b s)) (φ s) i (a s i) < compression (background (b s)) (φ s) i x)
    (hcurv : ∀ s i, 0 < deriv (deriv (compression (background (b s)) (φ s) i)) (a s i))
    (hgap : ∀ s i j, i ≠ j →
      2*|arrival (b s) (φ s) i-arrival (b s) (φ s) j| <
        |c (b s) i*arrival (b s) (φ s) i-c (b s) j*arrival (b s) (φ s) j|) :
    let h := fun s => mem_fields.mpr (hb s)
    let tests := fun s => test (h s) (hφ s) (hk s) (hm s) (hcurv s) (hgap s)
    let d₀ := fun s => timingData (h s) (tests s)
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∀ γ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ s, ∃ t y x l R G U,
          PlaneResult (b s) (φ s) ε ρ d (d₀ s) t y x l R G U ∧
          ChartBall A (max m 16) d (d₀ s) t x l N P (b s) ε ρ (φ s)
            (fun i j => EarlierBy (d₀ s i) (d₀ s j) γ) := by
  intro h tests d₀
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := formation_uniform m h hc tests hf hs
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,get⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨C,hC,all⟩ := get ρ hρ
  obtain ⟨A,cost⟩ := uniform_bounds hC
  refine ⟨A,cost.large,?_⟩
  intro γ hg
  obtain ⟨ε₀,hε₀,run⟩ := all γ hg
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he s
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := run ε he s
  exact ⟨t,y,x,l,R,G,U,plane,ball.charts cost (h s) (by omega) he.1 plane.neighborhood⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.charts_from_minima
#print axioms MHDFourCusp.MHD.General.charts_example
#print axioms MHDFourCusp.MHD.General.charts_uniform

