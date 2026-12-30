import MHDFourCusp.OrderStableMinimum
import MHDFourCusp.GeneralCompact
import MHDFourCusp.GeneralInitial

/-!
# Openness of the strict geometric and time comparisons
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Localization (Minimum of_initial_test)
variable {φ ψ : ℝ → State} {a τ : Family → ℝ} {β η : ℝ}

/-- Both orderings persist for times in one neighborhood in the fourfold
product. We take the separation at the original background. -/
theorem margin_neighborhood (h : InitialTest (background β) φ a τ)
    (inj : Function.Injective τ) :
    ∃ η > (0:ℝ), ∀ σ : Family → ℝ, (∀ i, dist (σ i) (τ i) < η) →
      (∀ i j, σ i < σ j ↔ τ i < τ j) ∧
      (∀ i j, i ≠ j → 2*|σ i-σ j| < |c β i*σ i-c β j*σ j|) := by
  have ev (i : Family) : Continuous (fun σ : Family → ℝ => σ i) := continuous_apply i
  have s : ∀ᶠ σ in 𝓝 τ, ∀ i j, i ≠ j →
      2*|σ i-σ j| < |c β i*σ i-c β j*σ j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ ne => (ne hij).elim
    have e : ∀ᶠ σ in 𝓝 τ, 2*|σ i-σ j| < |c β i*σ i-c β j*σ j| :=
      (continuous_const.mul ((ev i).sub (ev j)).abs).continuousAt.eventually_lt
        (((continuous_const.mul (ev i)).sub (continuous_const.mul (ev j))).abs.continuousAt)
        (h.margin i j hij)
    exact e.mono fun _ ht _ => ht
  have t : ∀ᶠ σ in 𝓝 τ, ∀ i j, τ i < τ j → σ i < σ j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : τ i < τ j
    · exact ((ev i).continuousAt.eventually_lt (ev j).continuousAt hij).mono fun _ lt _ => lt
    · exact Eventually.of_forall fun _ lt => (hij lt).elim
  obtain ⟨δ,hδ,ok⟩ := Metric.mem_nhds_iff.mp (t.and s)
  refine ⟨δ,hδ,?_⟩
  intro σ hs
  obtain ⟨lt,sep⟩ := ok (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr hs))
  refine ⟨fun i j => ⟨?_,lt i j⟩,sep⟩
  intro hij
  rcases lt_trichotomy (τ i) (τ j) with h₁|h₂|h₃
  · exact h₁
  · exact (hij.ne (congrArg σ (inj h₂))).elim
  · exact (hij.asymm (lt _ _ h₃)).elim

theorem common_radius {ι : Type} [Finite ι] (d : ι → ℝ) (pos : ∀ i, 0 < d i) :
    ∃ δ > (0:ℝ), ∀ i, δ ≤ d i := by
  have e : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i, δ < d i :=
    eventually_all.mpr fun i => gt_mem_nhds (pos i)
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,all⟩ := (hp.and (e.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,hδ,fun i => (all i).le⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.margin_neighborhood
#print axioms MHDFourCusp.MHD.General.Prescribed.common_radius
