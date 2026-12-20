import CoreData
import SpectralLaw

/-!
# Scalar inversion before testing the symbol

On an interval with positive slope the endpoints determine a single
scalar inverse. Its construction uses no coefficient information.
The compact image of the reference admits a fixed perturbation radius.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain FromGraph Normal SimpleWave Strip
open scoped Topology ContDiff
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {ψ : D → ℝ}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ v s T Tmax R : ℝ} {n : ℕ} {lo up : Point n}
  {ax : Axes e t a y θ l lo up R} {U : D → E}
variable {C : Corridor} {K : Set (Q ι E)} {M H ε c : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem BoundaryControl.cut (edge : BoundaryControl ax b U₀ C U t₀ v) (hs : s ≤ v) :
    BoundaryControl ax b U₀ C U t₀ s :=
  ⟨fun τ h => edge.order τ ⟨h.1,h.2.trans hs⟩,edge.initial,
    fun τ h => edge.ends τ ⟨h.1,h.2.trans hs⟩,
    fun τ h => edge.labels τ ⟨h.1,h.2.trans hs⟩⟩

omit [DecidableEq ι] in
theorem RootEquation.cut (eqn : RootEquation ax b A U₀ C U t₀ v) (hs : s ≤ v) :
    RootEquation ax b A U₀ C U t₀ s :=
  fun τ h => eqn τ ⟨h.1,h.2.trans hs⟩

omit [Fintype ι] [DecidableEq ι] in
theorem BoundaryControl.scalar [CompleteSpace D] (edge : BoundaryControl ax b U₀ C U t₀ v)
    (smooth : ContDiff ℝ ∞ U) (periodic : ∀ i, Function.Periodic U (ax.period i))
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (hs : s ∈ Icc t₀ v) (pos : Increasing ax b C U t₀ s) :
    ∃ Φ : D → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ τ ∈ Icc t₀ s, ∀ z, let x := ax.point τ z
      InnerRoot (branchLabel e a l b U₀ U x) (C.m τ) (C.M τ) (l x) (Φ x) := by
  obtain ⟨B,bracket,contains⟩ := edge.bracket smooth periodic span hs pos
  let f := Function.uncurry ax.point
  let Y := f '' (Icc t₀ s ×ˢ (univ : Set (Icc lo up)))
  have compact : IsCompact Y := (isCompact_Icc.prod isCompact_univ).image ax.continuous
  let π := fun x => (θ x,l x)
  have sub : π '' Y ⊆ B := by
    rintro _ ⟨_,⟨⟨τ,z⟩,⟨hτ,_⟩,rfl⟩,rfl⟩
    exact contains τ hτ z
  obtain ⟨Φ,hΦ,_,root⟩ := bracket.select
    (compact.image (θ.continuous.prodMk l.continuous)) sub
  refine ⟨Φ,hΦ,?_⟩
  intro τ hτ z
  have mem : ax.point τ z ∈ Y := ⟨(τ,z),⟨hτ,mem_univ _⟩,rfl⟩
  have rt := (root _ (mem_image_of_mem π mem)).self_of_nhds
  simpa only [Function.comp_apply,(ax.at_point τ z).1] using rt

theorem reference_margin {Ω V : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup V] {r : ℝ → Ω → V} {K : Set V}
    (hr : Continuous (Function.uncurry r)) (inside : ∀ τ ∈ Icc t₀ Tmax, ∀ z, r τ z ∈ interior K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ ∈ Icc t₀ Tmax, ∀ z p, ‖p-r τ z‖ ≤ ε → p ∈ interior K := by
  have hc : Continuous (fun x : V × (ℝ × Ω) => x.1 + r x.2.1 x.2.2) :=
    continuous_fst.add (hr.comp continuous_snd)
  have he : ∀ᶠ p in 𝓝 (0 : V), ∀ y ∈ Icc t₀ Tmax ×ˢ (univ : Set Ω),
      p + r y.1 y.2 ∈ interior K := by
    apply (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
    intro y hy
    refine (hc.tendsto (0,y)).eventually (isOpen_interior.mem_nhds ?_)
    simpa only [zero_add] using inside y.1 hy.1 y.2
  obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨ε,hε,?_⟩
  intro τ ht z p hp
  have mem : p - r τ z ∈ Metric.closedBall (0 : V) ε := by
    rwa [Metric.mem_closedBall,dist_zero_right]
  simpa only [sub_add_cancel] using hball mem (τ,z) ⟨ht,mem_univ _⟩

end
end Cusp.StripNorm
