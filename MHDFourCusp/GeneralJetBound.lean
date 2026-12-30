import MHDFourCusp.GeneralJetClose
import MHDFourCusp.GeneralJetRate

/-!
# Uniform two-derivative bounds on the physical time sources

The ε powers on each row follow from its exact rate identity.
The two label derivatives are included in the vector norm, also
at the upper endpoint of a tilted initial window.
-/

set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set Triple
open PlaneRays (Profile Background X α)
open PlaneFlow (Below)
open PlaneEquations (Point pulled amplitude)
open Interaction (graph spacing)
open Bootstrap (q)
open scoped ContDiff

theorem source_rates {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R τ : ℝ} {K : Set State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, R < |x| → φ p x = 0)
    (hk : IsCompact K) (hv : Convex ℝ K) (ho : K ⊆ oblique)
    (hK : ∀ p, background (b p) ∈ K) (ht : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Background T U (b p) K → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → z.1 ≤ τ → ∀ i,
        let y := q (α U) i z
        let F := free (b p) (φ p) i
        ‖lift (0,1) (dir (1,0) (amplitude i U (X U i))) y -
          ε^2 • lift (0,1) (sourceV i ∘ F) y‖ ≤ C * ε^3 ∧
        ‖lift (0,1) (dir (1,0) (spacing (X U i))) y -
          ε • lift (0,1) (sourceJ i ∘ F) y‖ ≤ C * ε^2 ∧
        ‖lift (0,1) (dir (1,0) (pulled U (X U i))) y -
          ε • lift (0,1) (sourceU i ∘ F) y‖ ≤ C * ε^2 := by
  obtain ⟨D,B,hD,_,est⟩ := variable_jets hb hc h hf hs hk hv ho hK ht
  obtain ⟨A,hA,cost⟩ := source_cost hk hv ho B
  refine ⟨A*D,mul_nonneg hA.le hD,?_⟩
  filter_upwards [est,self_mem_nhdsWithin] with ε hest he
  have he' : 0 < ε := he
  intro p T U bg hp h₀ z hz hτ i
  let y := q (α U) i z
  let F := free (b p) (φ p) i
  let V := nonlinear U (X U i) ε
  have hx : ContDiffAt ℝ ∞ (X U i) y := ((bg.velocity i).travel hz).smooth
  have hg : graph (X U i) y = z := bg.event_end i hz
  have hu : ContDiffAt ℝ ∞ U (graph (X U i) y) := by
    rw [hg]
    exact (bg.smooth _ hz).self_of_nhds
  have hu' : PlaneEquations.SolutionAt (b p) U (graph (X U i) y) := by
    rw [hg]
    exact bg.physical _ hz
  have huK : U (graph (X U i) y) ∈ K := by
    rw [hg]
    exact bg.states _ hz
  obtain ⟨hv',hj',hu''⟩ := physical_rates hu' (bg.characteristic i hz) hx hu he'.ne'
  have hF : ContDiffAt ℝ ∞ F y := (free_smooth (h p) _ _).contDiffAt
  obtain ⟨sv,sj,su⟩ := source_smooth i (z := F y) (ho (hK p))
  obtain ⟨hδ,h₁,h₂⟩ := hest p T U bg hp h₀ z hz hτ i
  obtain ⟨h₃,h₄,h₅⟩ := cost i (lift (0,1) V y) (lift (0,1) F y) huK (hK p) h₁ h₂
  exact ⟨(rate_bound (sq_nonneg _) hA.le hv' hF sv h₃ hδ).trans_eq (by rw [pow_succ ε 2]),
    (rate_bound he'.le hA.le hj' hF sj h₄ hδ).trans_eq (by rw [sq]),
    (rate_bound he'.le hA.le hu'' hF su h₅ hδ).trans_eq (by rw [sq])⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.source_rates
