import FriedrichsJetInterpolation
import FriedrichsCylinderLimitC1
import FriedrichsSmoothRepresentative
import Germ

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Filter
open scoped ContDiff Topology
noncomputable section
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem mixed_zero (α : List (Fin 3)) :
    Cusp.Chain.mixed ax α (fun _ : Point 2 => (0:E)) = 0 := by
  induction α with
  | nil => rfl
  | cons j α ih =>
    rw [Cusp.Chain.mixed_cons,show Cusp.Chain.directional ax j (fun _ : Point 2 => (0:E)) =
      (fun _ : Point 2 => (0:E)) by funext x; simp [Cusp.Chain.directional]]
    exact ih

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The unbounded cylinder causes no loss of regularity for compact
longitudinal truncations. Every spatial jet of such data is L². -/
theorem compact_longitudinal_jet_memLp (u : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) (R : ℝ)
    (hR : ∀ x : Cylinder3 p q, R < |x.1| → u x = 0) (α : List (Fin 3)) :
    MemLp (cylinderJet ax α u) 2 volume := by
  let U := cylinderJet ax α u
  have hU : Continuous U := continuous_of_continuous_cylinder_lift _
    (cylinderJet_comp_cover_smooth ax α u hu).continuous
  have hzero (x : Cylinder3 p q) (hx : R < |x.1|) : U x = 0 := by
    let y := cylinderSection x
    have hy : R < |y 0| := hx
    have hC : Continuous (fun z : Point 2 => |z 0|) := (continuous_apply 0).abs
    have hloc : u ∘ cover3 =ᶠ[𝓝 y] (fun _ => (0:E)) := by
      filter_upwards [continuousAt_const.eventually_lt hC.continuousAt hy] with z hz
      exact hR (cover3 z) hz
    unfold U cylinderJet
    exact ((Cusp.Germ.mixed_eventuallyEq ax α hloc).eq_of_nhds).trans (congrFun (mixed_zero (E := E) α) _)
  let K : Set (Cylinder3 p q) := Icc (-R) R ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hsub : Function.support U ⊆ K := by
    intro x hx
    refine ⟨abs_le.mp ?_,mem_univ _⟩
    exact le_of_not_gt (fun h => hx (hzero x h))
  exact hU.memLp_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_Icc.prod isClosed_univ)))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Exterior stationary profile derivatives have compact support, but
the profile itself may have a nonzero constant state at each end. -/
theorem stationary_cylinder_jet_memLp (u : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) (R : ℝ) (uR uL : E)
    (hR : ∀ x : Cylinder3 p q, R < x.1 → u x = uR)
    (hL : ∀ x : Cylinder3 p q, x.1 < -R → u x = uL)
    (α : List (Fin 3)) (hα : α ≠ []) :
    MemLp (cylinderJet ax α u) 2 volume := by
  let U := cylinderJet ax α u
  have hU : Continuous U := continuous_of_continuous_cylinder_lift _
    (cylinderJet_comp_cover_smooth ax α u hu).continuous
  have hconst (c : E) : Cusp.Chain.mixed ax α (fun _ : Point 2 => c) = 0 := by
    cases α with
    | nil => exact (hα rfl).elim
    | cons j β =>
      rw [Cusp.Chain.mixed_cons,show Cusp.Chain.directional ax j (fun _ : Point 2 => c) =
        (fun _ : Point 2 => (0:E)) by funext x; simp [Cusp.Chain.directional]]
      exact mixed_zero (E := E) β
  have hzero (x : Cylinder3 p q) (hx : R < |x.1|) : U x = 0 := by
    let y := cylinderSection x
    have hC : Continuous (fun z : Point 2 => z 0) := continuous_apply 0
    have hlocal (c : E) (h : u ∘ cover3 =ᶠ[𝓝 y] (fun _ => c)) : U x = 0 :=
      ((Cusp.Germ.mixed_eventuallyEq ax α h).eq_of_nhds).trans (congrFun (hconst c) _)
    rw [lt_abs] at hx
    rcases hx with hx | hx
    · apply hlocal uR
      filter_upwards [continuousAt_const.eventually_lt hC.continuousAt hx] with z hz
      exact hR (cover3 z) hz
    · apply hlocal uL
      filter_upwards [hC.continuousAt.eventually_lt continuousAt_const (show y 0 < -R by change x.1 < -R; linarith)] with z hz
      exact hL (cover3 z) hz
  let K : Set (Cylinder3 p q) := Icc (-R) R ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hsub : Function.support U ⊆ K := by
    intro x hx
    refine ⟨abs_le.mp ?_,mem_univ _⟩
    exact le_of_not_gt (fun h => hx (hzero x h))
  exact hU.memLp_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_Icc.prod isClosed_univ)))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem stationary_cylinder_jet_bounded (u : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) (R : ℝ) (uR uL : E)
    (hR : ∀ x : Cylinder3 p q, R < x.1 → u x = uR)
    (hL : ∀ x : Cylinder3 p q, x.1 < -R → u x = uL)
    (α : List (Fin 3)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖cylinderJet ax α u x‖ ≤ M := by
  let U := cylinderJet ax α u
  have hU : Continuous U := continuous_of_continuous_cylinder_lift _
    (cylinderJet_comp_cover_smooth ax α u hu).continuous
  have hconst (hα : α ≠ []) (c : E) : Cusp.Chain.mixed ax α (fun _ : Point 2 => c) = 0 := by
    cases α with
    | nil => exact (hα rfl).elim
    | cons j β =>
      rw [Cusp.Chain.mixed_cons,show Cusp.Chain.directional ax j (fun _ : Point 2 => c) =
        (fun _ : Point 2 => (0:E)) by funext x; simp [Cusp.Chain.directional]]
      exact mixed_zero (E := E) β
  have hzero (hα : α ≠ []) (x : Cylinder3 p q) (hx : R < |x.1|) : U x = 0 := by
    let y := cylinderSection x
    have hC : Continuous (fun z : Point 2 => z 0) := continuous_apply 0
    have hlocal (c : E) (h : u ∘ cover3 =ᶠ[𝓝 y] (fun _ => c)) : U x = 0 :=
      ((Cusp.Germ.mixed_eventuallyEq ax α h).eq_of_nhds).trans (congrFun (hconst hα c) _)
    rw [lt_abs] at hx
    rcases hx with hx | hx
    · apply hlocal uR
      filter_upwards [continuousAt_const.eventually_lt hC.continuousAt hx] with z hz
      exact hR (cover3 z) hz
    · apply hlocal uL
      filter_upwards [hC.continuousAt.eventually_lt continuousAt_const (show y 0 < -R by change x.1 < -R; linarith)] with z hz
      exact hL (cover3 z) hz
  let K : Set (Cylinder3 p q) := Icc (-R) R ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩ := (hK.image hU.norm).bddAbove
  let N := max (max ‖uR‖ ‖uL‖) (max M 0)
  refine ⟨N,(le_max_right M 0).trans (le_max_right _ _),fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hM ⟨x,hx,rfl⟩).trans ((le_max_left M 0).trans (le_max_right _ _))
  · have hR' : R < |x.1| := by
      by_contra! H
      exact hx ⟨abs_le.mp H,mem_univ _⟩
    by_cases hα : α = []
    · subst α
      have he : U x = u x := congrArg u (cover3_cylinderSection x)
      change ‖U x‖ ≤ N
      rw [he]
      rw [lt_abs] at hR'
      rcases hR' with h | h
      · rw [hR x h]
        exact (le_max_left _ _).trans (le_max_left _ _)
      · rw [hL x (by linarith)]
        exact (le_max_right _ _).trans (le_max_left _ _)
    · change ‖U x‖ ≤ N
      rw [hzero hα x hR',norm_zero]
      exact (le_max_right M 0).trans (le_max_right _ _)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem stationary_cylinder_low_bounded (u : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) (R : ℝ) (uR uL : E)
    (hR : ∀ x : Cylinder3 p q, R < x.1 → u x = uR)
    (hL : ∀ x : Cylinder3 p q, x.1 < -R → u x = uL) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ β, β.length ≤ n → ∀ x, ‖cylinderJet ax β u x‖ ≤ M := by
  classical
  choose M hM hB using stationary_cylinder_jet_bounded u hu R uR uL hR hL
  refine ⟨∑ β ∈ StripNorm.words (Fin 3) n, M β, Finset.sum_nonneg (fun β _ => hM β),?_⟩
  intro β hβ x
  exact (hB β x).trans (Finset.single_le_sum (fun i _ => hM i) (StripNorm.mem_words.mpr hβ))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.compact_longitudinal_jet_memLp

#print axioms Cusp.LocalConstruction.stationary_cylinder_jet_memLp

#print axioms Cusp.LocalConstruction.stationary_cylinder_jet_bounded

#print axioms Cusp.LocalConstruction.stationary_cylinder_low_bounded
