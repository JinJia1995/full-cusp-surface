import MHDFourCusp.FieldBall
import MHDFourCusp.GeneralFormationCharts

/-!
# The single-pressure-profile conclusion on arbitrary compact families
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {b q : I → ℝ} {V : I → ℝ → ℝ} {D : ℝ}
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200

/-- The constants controlling the time comparisons are chosen before the
regularity order of the ball, the state radius and the amplitude. No
parameter needs to be excluded at the critical field. -/
theorem formation_compact (m : ℕ)
    (hb : ∀ s, b s ∈ fields) (hc : Continuous b)
    (h : ∀ s, Shape (V s) (q s))
    (hf : ∀ n, Continuous (jet (fun s => (h s).plane) n))
    (hs : ∀ s y, D < |y| → pulse (V s) y = 0) :
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ s, ∃ t y x l R G U,
      PlaneResult (b s) (pulse (V s)) ε ρ d (prediction (h s) (hb s)) t y x l R G U ∧
      Ball (b s) (q s) ε ρ A K (max m 16) N P (V s) d (prediction (h s) (hb s)) t x l := by
  obtain ⟨S,hS,bound⟩ := shift_bound hb hc h hf hs
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := charts_uniform m
    (b := b) (a := fun s => label (q s)) (φ := fun s => pulse (V s))
    (fun s => mem_fields.mp (hb s)) hc (fun s => (h s).plane) hf hs
    (fun s => (h s).positive (hb s)) (fun s => (h s).minimizer (hb s))
    (fun s => (h s).curvature (hb s)) (fun s => (h s).separated (hb s))
  have hd := d.positive.2.2.2.2.2.2
  refine ⟨d,2*(2*d.C+3+S),by positivity,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,all⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,run⟩ := all ρ hρ
  obtain ⟨ε₀,hε₀,get⟩ := run 1 one_pos
  refine ⟨A,hA,min ε₀ 1,lt_min hε₀ one_pos,?_⟩
  intro ε he s
  obtain ⟨small,one⟩ := lt_min_iff.mp he.2
  obtain ⟨t,y,x,l,R,G,U,plane,charts⟩ := get ε ⟨he.1,small⟩ s
  exact ⟨t,y,x,l,R,G,U,plane,ball (h s) (hb s) ⟨he.1,one⟩ hS (bound s)
    plane.neighborhood charts⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.formation_compact
