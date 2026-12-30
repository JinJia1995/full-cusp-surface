import MHDFourCusp.FieldWiden
import MHDFourCusp.FieldUniform
import MHDFourCusp.FieldRefine

/-!
# A uniform comparison of all four cusp times across profiles and fields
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

/-- Within the given compact family and closed field interval, the
profile and field can both be chosen after ε. No regularity of the choice of
profile or field as a function of ε is needed. -/
theorem transition_compact (m : ℕ)
    (h : ∀ s, Shape (V s) (q s))
    (hj : ∀ n, Continuous (jet (fun s => (h s).plane) n))
    (hs : ∀ s y, D < |y| → pulse (V s) y = 0) :
    (∀ s, 0 < deriv (fun b => difference b (strength (V s) (q s))) b₀ ∧
      ν (V s) (q s) = -sigma (V s) (q s) b₀ / deriv (fun b => difference b (strength (V s) (q s))) b₀) ∧
    ∃ C > (0:ℝ),
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ s, ∀ b : ↥fields, ∃ t y x l R G U,
      PlaneResult b (pulse (V s)) ε ρ d (prediction (h s) b.property) t y x l R G U ∧
      BallWith (Transition (V s) (q s) b ε K C) b (q s) ε ρ A K (max m 16) N P (V s) d
        (prediction (h s) b.property) t x l := by
  letI : CompactSpace fields := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨d,K,hK,ρ₀,hρ₀,N₀,hN₀,go⟩ := formation_compact m (I := I × ↥fields)
    (b := fun s => s.2) (V := fun s => V s.1) (q := fun s => q s.1)
    (fun s => s.2.property) (continuous_subtype_val.comp continuous_snd) (fun s => h s.1)
    (fun n => (hj n).comp continuous_fst) (fun s => hs s.1)
  obtain ⟨C,hC,e,he,step⟩ := common_transition h hj hs hK
  refine ⟨fun s => (h s).first_correction,C,hC,d,K,hK,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,all⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,ε₀,hε₀,get⟩ := all ρ hρ
  refine ⟨A,hA,min ε₀ e,lt_min hε₀ he,?_⟩
  intro ε hε s b
  obtain ⟨small,size⟩ := lt_min_iff.mp hε.2
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := get ε ⟨hε.1,small⟩ (s,b)
  exact ⟨t,y,x,l,R,G,U,plane,ball.strengthen
    (step ε ⟨hε.1,size⟩ s b b.property)⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.transition_compact
