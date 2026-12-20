import FullCuspContinuation

/-!
# Complete formation and the exact boundary in a fixed propagation cone

A larger compact state set W is chosen before the data. This leaves
room for the solution to evolve across any regular point. The speed
bound ν is valid on W and the graph slopes are smaller than 1/(8ν).
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}
open FullAtlas FullRestart Branch
open scoped ContDiff

variable {K ν C : ℝ} {W : Set E}


def ExactBoundary (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (Ω W : Set E) (ν : ℝ) {U : Space 2 → E} {R : Y 2 → ℝ} (Z : Chart U R) : Prop :=
  let P := fixedCone (problem A D Ω U) W ν
  ∃ d : Development P, Greatest d ∧ d.dom = unionDom P ∧
    below R ⊆ d.dom ∧ EqOn d.sol U (below R) ∧
    frontier d.dom ∩ roof R = range Z.contact

structure Complete (s : Foliation b J K (8*ν) C) (c : Constants) (W : Set E) : Prop where
  detailed : Detailed s c
  restart : ∀ x y, x ≠ (chart s.covered).location y →
    Overshoot (problem A D Ω (field s.covered)) (T s.covered) (field s.covered)
      (event (T s.covered y) x y)
  boundary : ExactBoundary A D Ω W ν (chart s.covered)

structure Uniform (b : FrameData g N center radius τ) (W : Set E)
    (K ν C η : ℝ) : Prop where
  compact : IsCompact W
  inside : W ⊆ Ω
  buffer : b.K ⊆ interior W
  derivative : 0 < K
  speed : 1 ≤ ν
  chart : 0 < C
  threshold : 0 < η
  flux : SpeedBound (problem A D Ω 0) B W ν

variable [FiniteDimensional ℝ E]

theorem Foliation.complete (s : Foliation b J K (8*ν) C) {η : ℝ} {c : Constants}
    (sys : Symmetric A D B Ω) (h : Uniform b W K ν C η)
    (details : Detailed s c)
    (extend : ∀ x y, x ≠ (chart s.covered).location y →
      Overshoot (problem A D Ω (field s.covered)) (T s.covered) (field s.covered)
        (event (T s.covered y) x y)) : Complete s c W := by
  have sol := details.formation.solution
  have slope : tilt w x₀ s.δ * ν < 1 := by linarith only [s.shallow]
  refine ⟨details,extend,?_⟩
  exact sharp_boundary (P := problem A D Ω (field s.covered))
    sys h.compact h.inside h.speed h.flux per_pos b.compact h.buffer sol.classical
    (fun _ _ => rfl) sol.topPeriod sol.fieldPeriod sol.positive s.fields.nonneg slope
    (Assembly.slope s.covered s.fields) (chart s.covered) extend

set_option maxHeartbeats 900000 in
theorem FrameData.complete (b : FrameData g N center radius τ) (prod : Produces b)
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) :
    ∃ (W : Set E) (K ν C η : ℝ) (c : Constants), Uniform b W K ν C η ∧
      ∀ J : Init E, WeakPerturbation N per center radius J → size N center radius J ≤ η →
        ∃ s : Foliation b J K (8*ν) C, Complete s c W := by
  obtain ⟨W,cp,safe,buffer⟩ := state_buffer b.compact sys.domain b.inside
  obtain ⟨ν,hn,speed⟩ := fixed_speed (Q := problem A D Ω 0) sys cp safe
  have inc : b.K ⊆ W := buffer.trans interior_subset
  have smallSpeed : SpeedBound (problem A D Ω 0) B b.K ν :=
    fun j v hv z => speed j v (inc hv) z
  obtain ⟨K,C,e,hK,hC,he,start⟩ := b.at_speed prod sys prof hτ hT tight (8*ν)
  obtain ⟨c,details⟩ := b.constants sys hτ hT tight hK hC
  obtain ⟨e',he',restart⟩ := b.restart sys prof hτ hT tight hn smallSpeed
  let η := min e (min e' 1)
  have hp : Uniform b W K ν C η :=
    ⟨cp,safe,buffer,hK,hn,hC,lt_min he (lt_min he' one_pos),speed⟩
  refine ⟨W,K,ν,C,η,c,hp,?_⟩
  intro J data norm
  obtain ⟨n₁,n₂,n₃⟩ : size N center radius J ≤ e ∧ size N center radius J ≤ e' ∧
      size N center radius J ≤ 1 := by simpa [η,le_min_iff] using norm
  obtain ⟨s⟩ := start J data n₁
  exact ⟨s,s.complete sys hp
    (details s (by linarith) (speed_enlarge sys b.inside inc hn speed) data n₃)
    (restart s data n₂)⟩

/-- Quantifiers of the original short time window followed by the
order, support interval, constants and the small physical perturbation. -/
theorem complete_with_amplitude (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    ∃ (g : Setup A D B Ω f w x₀ ℓ) (σ : ℝ), 0 < σ ∧ σ < Plane.T w x₀ ∧
    σ ≤ g.shapeTol ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ center radius : ℝ,
    ∃ (b : FrameData g N center radius τ) (W : Set E) (K ν C η : ℝ) (c : Constants),
      Uniform b W K ν C η ∧ ∀ J : Init E, WeakPerturbation N per center radius J →
        size N center radius J ≤ η → ∃ s : Foliation b J K (8*ν) C, Complete s c W := by
  obtain ⟨g,σ,hσ,ht,run⟩ := construct sys prof ℓ unit
  refine ⟨g,min σ g.shapeTol,lt_min hσ g.shapeTol_pos,
    (min_le_left _ _).trans_lt ht,min_le_right _ _,?_⟩
  intro τ hτ small
  obtain ⟨short,tight⟩ := le_min_iff.mp small
  obtain ⟨N₀,solve⟩ := run τ hτ short
  refine ⟨N₀,?_⟩
  intro N hN center radius
  obtain ⟨b,prod⟩ := solve N hN center radius
  exact ⟨b,b.complete prod sys prof hτ (short.trans_lt ht) tight⟩

end
end Cusp.FullClock

#print axioms Cusp.FullClock.complete_with_amplitude
