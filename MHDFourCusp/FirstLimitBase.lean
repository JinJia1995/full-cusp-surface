import MHDFourCusp.FirstComplete
import MHDFourCusp.TiltedRestart27ArrivalJets

/-!
# Bounds on all physical derivatives in the flat lower region

The horizontal comparison development is identified on open germs
with each member of a prescribed sequence of greatest developments.
This permits the very same approximation sequence used by the four
incoming charts to pass to the first full slab.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9300
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary Family
open PressureWord (jet)
open scoped ContDiff

theorem flat_words {N : ℕ} (hN : 15 ≤ N) {r c : ℝ} (hr : 0 < r) (ball : Ball c) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ (ξ : ℕ → Space → State) (d : ∀ j, Development (perturbedProblem ε (ξ j))),
        (∀ j, (ContDiff ℝ ∞ (ξ j) ∧ GraphStep.Periods (ξ j)) ∧ SmallData N P ε (ξ j) ∧
          (∀ z, Divergence.datumDiv (ξ j) z = 0) ∧ Greatest (d j)) →
        ∃ H ≥ (0:ℝ), ∀ j z, 0 < clock z → clock z < τ rightFast-ε^50/2 →
          z ∈ (d j).dom ∧ ContDiffAt ℝ ∞ (d j).sol z ∧
          (d j).sol z ∈ Metric.closedBall rest c ∧
          ∀ α : PressureWord.Word, α.length ≤ 12 → ‖jet α (d j).sol z‖ ≤ H := by
  obtain ⟨F,p,P,_,hP,start⟩ :=
    ReferenceComparison.complete_reference (by omega : 6 ≤ N) (le_refl 2) hr
  obtain ⟨B,m,L,n,_,_,hL,refs⟩ := Horizontal.flat_reference N hr
  have tiny : ∀ᶠ e in 𝓝 (0:ℝ), e^2/2+L*e < c :=
    (show ContinuousAt (fun e : ℝ => e^2/2+L*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using ball.pos)
  refine ⟨P,hP,?_⟩
  filter_upwards [start,refs,tiny.filter_mono nhdsWithin_le_nhds,Ioc_mem_nhdsGT zero_lt_one]
    with ε go ref small he D C T U τ a x g ξ d input
  obtain ⟨V,v⟩ := Horizontal.reference_exists g
  choose u arr using fun j => go g v (ξ j) (input j).1 (input j).2.1 (input j).2.2.1
  obtain ⟨H,hH,words⟩ := arrival_words_regular he.1 v he.2 ball small.le hL.le
    (ref g v) (by omega) arr
  refine ⟨H,hH,?_⟩
  intro j z ht hz
  have mem : z ∈ lowerDomain (fun _ => τ rightFast) ε := ⟨ht.le,hz⟩
  have live := (arr j).inside mem
  obtain ⟨dom,eq⟩ := (arr j).unique (d j) (input j).2.2.2
  have same : (d j).sol =ᶠ[𝓝 z] (u j).sol :=
    eventually_of_mem ((u j).nhds_of_pos live ht) fun _ hy => (eq hy).symm
  refine ⟨dom ▸ live,((arr j).regular _ mem ht).congr_of_eventuallyEq same,?_,?_⟩
  · rw [same.eq_of_nhds]
    exact state_range_regular he.1 small.le (ref g v) (by omega) arr j z mem ht
  intro α hα
  rw [(PressureWord.jet_congr same α).eq_of_nhds]
  exact words j z mem ht α (by omega)

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.flat_words
