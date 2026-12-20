import FullCuspSync

/-!
# The physical solution obtained by gluing clocks

The derivative field on the entire incoming domain is the derivative
relative to that domain. Its continuity and the differential equation
hold also at time zero. The almost everywhere initial equality uses
the original weak datum.
-/
namespace Cusp.FullClock
open Set Filter Cartesian SimpleWave Strip StripNorm Branch FullBoundary FullAtlas
  FullAtlas.Cuts MeasureTheory
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E}
  {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
  {k : Cuts (Parameter δ) 2 E}

def RightSolution (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (T : Y 2 → ℝ) (U : Space 2 → E) : Prop :=
  ∃ W : Space 2 → Space 2 →L[ℝ] E, ContinuousOn W (below T) ∧
    ∀ x ∈ below T, HasFDerivWithinAt U (W x) (below T) x ∧
      W x (e none) + A (U x) (W x (e (some 0))) +
        (∑ j, D j (U x) (W x (e (some j.succ)))) = 0

structure Solution (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (f : ℝ → E) (J : Init E) (K : Set E) (T : Y 2 → ℝ) (U : Space 2 → E) : Prop where
  classical : Overlap.Classical A D K T U
  right : RightSolution A D T U
  trace : ∀ᵐ z ∂volume, U (spatial 2 z) = f (z 0) + J [] z
  topPeriod : ∀ i : Fin 2, Function.Periodic T (per i • (Pi.single i 1 : Y 2))
  fieldPeriod : ∀ i : Fin 2, ∀ p ∈ below T, U (p + per i • e (some i.succ)) = U p
  positive : ∀ y, 0 < T y

theorem right_solution (M : Matches b c m k.toSeparate)
    (h : k.Covered) (reg : ContDiffOn ℝ 1 (field h) (below (T h))) :
    RightSolution A D (T h) (field h) := by
  have ud : UniqueDiffOn ℝ (below (T h)) := Overlap.domain_diff (continuous_top h)
  refine ⟨fderivWithin ℝ (field h) (below (T h)),reg.continuousOn_fderivWithin ud le_rfl,?_⟩
  intro p hp
  let i := pick h (transverse p)
  have id : k.U i = (c i).U := congrFun M.field i
  have top : k.H i = (c i).H := congrFun M.top i
  have dom : Overlap.domain (k.H i) = FullCurrent.graphRegion i.d (c i).S := by
    ext z
    rw [top]
    change (_ ∧ time 2 z < (c i).S*(1+i.d _)) ↔ _ ∧ time 2 z < (1+i.d _)*(c i).S
    rw [mul_comm (c i).S]
    rfl
  have mem : p ∈ Overlap.domain (k.H i) := hp
  have nb : Overlap.domain (k.H i) ∈ 𝓝[below (T h)] p := by
    have live := (isOpen_lt (time 2).continuous ((k.cH i).comp continuous_transverse)).mem_nhds mem.2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds live] with z hz hz'
    exact ⟨hz.1,hz'⟩
  have agree : EqOn (field h) (c i).U (Overlap.domain (k.H i)) := by
    rw [← id]
    exact fun z hz => field_eq h i z hz
  obtain ⟨W,_,jet⟩ := (c i).right
  rw [← dom] at jet
  obtain ⟨d,eq⟩ := jet p mem
  have hd := (d.congr' agree mem).mono_of_mem_nhdsWithin nb
  rw [hd.fderivWithin (ud p hp)]
  refine ⟨hd,?_⟩
  rw [agree mem]
  exact eq

theorem glued_solution (M : Matches b c m k.toSeparate) (hδ : 0 < δ)
    (hdata : Assembly.OnCuts (problem A D Ω (c (flat hδ)).U)
      b.K (2*Plane.T w x₀*(8*δ)) k.toSeparate) (h : k.Covered) :
    Solution A D f J b.K (T h) (field h) := by
  have cl := Assembly.classical h hdata
  have periodic := M.periodic hδ
  refine ⟨cl,right_solution M h cl.smooth,?_,?_,?_,Assembly.positive h⟩
  · filter_upwards [(c (flat hδ)).physical.trace] with z hz
    exact (initial h hdata.base (spatial 2 z) rfl).trans hz
  · intro i y
    have ht := Assembly.periodic_top h periodic i (event 0 0 y)
    rw [transverse_shift,transverse_event] at ht
    exact ht
  · intro i p hp
    let j := pick h (transverse p)
    change field h (p + (problem A D Ω (c (flat hδ)).U).period i • e (some i.succ)) = k.U j p
    rw [field_eq h j,periodic.state j i p]
    rw [Assembly.shift_time,periodic.height]
    exact hp

/-- The speed bound can be fixed with the zero placeholder for the data
since it only involves the matrices. -/
theorem greatest_incoming [FiniteDimensional ℝ E]
    (sys : Symmetric A D B Ω) {ν : ℝ} (hn : 1 ≤ ν)
    (speed : SpeedBound (problem A D Ω 0) B b.K ν)
    (M : Matches b c m k.toSeparate) (hδ : 0 < δ)
    (hdata : Assembly.OnCuts (problem A D Ω (c (flat hδ)).U)
      b.K (2*Plane.T w x₀*(8*δ)) k.toSeparate)
    (small : (2*Plane.T w x₀*(8*δ))*ν < 1) (h : k.Covered) :
    let P := fixedCone (problem A D Ω (c (flat hδ)).U) b.K ν
    ∃ d : Development P, Greatest d ∧ d.dom = unionDom P ∧
      below (T h) ⊆ d.dom ∧ EqOn d.sol (field h) (below (T h)) ∧
      range (chart h).contact ⊆ frontier d.dom := by
  have s := glued_solution M hδ hdata h
  exact incoming_boundary (Q := problem A D Ω (c (flat hδ)).U)
    sys b.compact b.inside hn speed s.classical (initial h hdata.base)
    s.topPeriod s.fieldPeriod s.positive hdata.nonneg small
    (Assembly.slope h hdata) (chart h)

#print axioms glued_solution
#print axioms greatest_incoming

end
end Cusp.FullClock
