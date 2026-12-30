import MHDFourCusp.FieldThreshold

/-!
# Four incoming cusp surfaces and magnetic-field order on a compact class
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {V : I → ℝ → ℝ} {q : I → ℝ} {D : ℝ}


/-- The pressure profiles satisfy the original nonnegativity assumption.
The test on their variation is used only at the critical field. All
parameters are fixed before ε, the individual profile, b and the data. -/
theorem formation_field_uniform (m : ℕ)
    (h : ∀ s, Shape (V s) (q s)) (hv : ∀ s x, 0 ≤ V s x)
    (hj : ∀ n, Continuous (jet (fun s => (h s).plane) n))
    (hs : ∀ s y, D < |y| → pulse (V s) y = 0) :
    (∀ s, 0 < deriv (fun b => difference b (strength (V s) (q s))) b₀ ∧
      ν (V s) (q s) = -sigma (V s) (q s) b₀ / deriv (fun b => difference b (strength (V s) (q s))) b₀) ∧
    ∃ H > (0:ℝ), (∀ s, tail (V s) (q s) ≤ 396/100 * V s (q s) →
      0 < ν (V s) (q s) ∧ 2*H ≤ -sigma (V s) (q s) b₀) ∧
    ∃ C > (0:ℝ),
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∀ δ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ s, ∀ b : ↥fields, ∃ t y x l R G U,
      PlaneResult b (pulse (V s)) ε ρ d (prediction (h s) b.property) t y x l R G U ∧
      BallWith (Orders (V s) (q s) b ε K C δ H) b (q s) ε ρ A K (max m 16) N P (V s) d
        (prediction (h s) b.property) t x l := by
  obtain ⟨der,C,hC,d,K,hK,ρ₀,hρ₀,N₀,hN₀,go⟩ := transition_compact m h hj hs
  obtain ⟨M,hM,bound⟩ := common_bound h hj hs
  obtain ⟨H,hH,margin⟩ := time_margin h hj hs hv
  refine ⟨der,H,hH,fun s ht => ⟨(h s).ν_pos (hv s) ht,margin s ht⟩,
    C,hC,d,K,hK,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,all⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,e,he,get⟩ := all ρ hρ
  refine ⟨A,hA,?_⟩
  intro δ hδ
  obtain ⟨ε₀,hε₀,small⟩ := order_threshold hM hK hC hδ hH he
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε s b
  obtain ⟨lt,fixed,drift,cut,size⟩ := small ε hε
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := get ε ⟨hε.1,lt⟩ s b
  exact ⟨t,y,x,l,R,G,U,plane,ball.improve fun _ _ =>
    orders (h s) hε.1 hδ hH (fixed _ (bound s).1) drift cut size (margin s)⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.formation_field_uniform
