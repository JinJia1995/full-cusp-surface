import MHDFourCusp.GeneralSlab
import MHDFourCusp.GeneralSlabCompact

/-!
# A common maximal slab for limits of smooth data

The smaller state ball is chosen before approximation. Its closure
lies strictly inside the neighborhood used for the limiting solution.
The limit is identified with the actual greatest classical solution in
every larger positive-pressure domain.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.General.Slab
open Cusp FullBoundary Set Filter Topology
open PressureEnergy (Point Space)
open Divergence (Field)
open CartesianEnergy (clock)
open CartesianEnergy.FiniteLimit (along value)
open scoped ContDiff

variable {g : ℕ → Cauchy.Datum} {g₀ : Cauchy.Datum} {b r T σ C : ℝ} {m : ℕ}

def Classical (g₀ : Cauchy.Datum) (b r T σ C : ℝ) (m : ℕ) : Prop :=
  ∀ W : Set State, IsOpen W → W ⊆ Ω → Metric.ball (background b) r ⊆ W →
  ∃ d : Development (Cauchy.problem W g₀),
    Greatest d ∧ d.dom = unionDom (Cauchy.problem W g₀) ∧ Physical d ∧
    Cauchy.under (fun _ _ => T) ⊆ d.dom ∧
    ∀ z ∈ Cauchy.under (fun _ _ => T), d.sol z ∈ Metric.closedBall (background b) (r/2) ∧
      d.sol z ∈ zone ∧ (0 < clock z → ContDiffAt ℝ m d.sol z ∧ Fees m σ C d.sol z)

theorem Uniform.regular (h : Uniform g₀ b r T σ C m) (safe : Metric.ball (background b) r ⊆ Ω) :
    ∃ U : Field, Cauchy.Regular (Metric.ball (background b) r) g₀ (fun _ _ => T) U ∧
      ∀ z ∈ Cauchy.under (fun _ _ => T), 0 < clock z →
        ContDiffAt ℝ ∞ U z ∧ Fees m σ C U z := by
  obtain ⟨d,_,_,phys,live,loc⟩ := h Ω domain_open (Subset.refl Ω) safe
  refine ⟨d.sol,⟨fun z hz => (loc z hz).1,?_,fun i z hz => d.shift i z (live hz),
    fun z hz => d.smooth z (live hz),?_⟩,fun z hz => (loc z hz).2.2⟩
  · intro x y
    exact (d.trace _ (FullAtlas.time_event _ _ _)).trans (Cauchy.initial_value _ _ _ _)
  intro z hz ht
  exact ((phys z (live hz)).2 ht).2.2.2.1

theorem limit (hm : 1 ≤ m) (hr : 0 < r) (hT : 0 < T) (hC : 0 ≤ C) (hσ : 1 ≤ σ)
    (safe : Safe r) (hb : b ∈ fields)
    (init : ∀ x y, Tendsto (fun j => g j x y) atTop (𝓝 (g₀ x y)))
    (div : ∀ x, Divergence.datumDiv (MaterialPath.datum g₀) x = 0)
    (seq : ∀ j, Uniform (g j) b (r/2) T σ C (m+1)) :
    Classical g₀ b r T σ C m := by
  have hood := (safe.cone hb).1
  have inner : Metric.ball (background b) (r/2) ⊆ Ω :=
    (Metric.ball_subset_ball (half_lt_self hr).le).trans hood.pressure
  choose U reg fee using fun j => (seq j).regular inner
  obtain ⟨ok,lim⟩ := compact hm hr hT hC hσ hood.pressure init reg fee
  intro W op press sub
  let v := enlarge sub (ok.development hood (Cauchy.Admissible.flat hT))
  obtain ⟨d,hg,dom,_⟩ := Cauchy.maximal op press v
  obtain ⟨incl,eq⟩ := hg v
  refine ⟨d,hg,dom,MaterialPath.physical_C1 d press div,incl,?_⟩
  intro z hz
  have bound : d.sol z ∈ Metric.closedBall (background b) (r/2) := by
    rw [eq hz]
    exact (lim z hz).1
  refine ⟨bound,safe b hb (Metric.closedBall_subset_closedBall (half_lt_self hr).le bound),?_⟩
  intro ht
  have germ : d.sol =ᶠ[𝓝 z] value U :=
    eventually_of_mem (v.nhds_of_pos hz ht) (fun _ hy => eq hy)
  obtain ⟨diff,cost,_⟩ := (lim z hz).2.2 ht
  refine ⟨diff.congr_of_eventuallyEq germ,?_⟩
  intro α ha hn
  rw [(PressureWord.jet_congr germ α).eq_of_nhds]
  exact cost α ha hn

theorem Classical.shorten {S : ℝ} (h : Classical g₀ b r T σ C m) (hs : S ≤ T) :
    Classical g₀ b r S σ C m := by
  intro W op press sub
  obtain ⟨d,hd,dom,phys,live,germ⟩ := h W op press sub
  have incl : Cauchy.under (fun _ _ => S) ⊆ Cauchy.under (fun _ _ => T) :=
    fun _ hp => ⟨hp.1,lt_of_lt_of_le hp.2 hs⟩
  exact ⟨d,hd,dom,phys,incl.trans live,fun p hp => germ p (incl hp)⟩

end MHDFourCusp.MHD.General.Slab
end
#print axioms MHDFourCusp.MHD.General.Slab.Uniform.regular
#print axioms MHDFourCusp.MHD.General.Slab.limit
