import MHDFourCusp.GeneralEntranceBand

/-!
# Uniform fixed incoming bands for a compact family of data
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {c : PlaneBounds} {D A s L : ℝ}

theorem entrance_bands (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hs : ∀ p x, c.D < |x| → φ p x = 0) (N : ℕ) :
    ∃ w > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p,
      ∀ {ρ t y x l R G U}, PlaneResult (b p) (φ p) ε ρ c (timingData (hb p) (hm p)) t y x l R G U →
        ∀ i, EntranceBand c i (b p) ε w B (t i) (y i) (x i) (timingData (hb p) (hm p) i) R U N := by
  obtain ⟨hD,hA,ht⟩ := c.scales
  obtain ⟨_,_,hW,hL,_,hr,_⟩ := c.positive
  obtain ⟨B,hB,estimate⟩ := interior_rays hb hc hm hf hD hs hA ht hL.le N
  let L := min 1 (min c.r (c.A-c.D))
  have hL' : 0 < L := lt_min zero_lt_one (lt_min hr (by linarith only [hD,hA]))
  have hw : ∀ᶠ w : ℝ in 𝓝[>] 0, w < L ∧ (B+2)*w < c.W := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (gt_mem_nhds hL').and
      ((show ContinuousAt (fun x : ℝ => (B+2)*x) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using hW))
  obtain ⟨w,hw₀,hw₁,hw₂⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and hw).exists
  change 0 < w at hw₀
  refine ⟨w,hw₀,B,hB,?_⟩
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ε^50 < w ∧ c.C*ε+w < L :=
    ((show ContinuousAt (fun x : ℝ => x^50) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hw₀)).and
      ((show ContinuousAt (fun x : ℝ => c.C*x+w) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using hw₁))
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds,estimate] with ε he hε est
  intro p ρ t y x l R G U sol i
  exact sol.band he hε.1 (label_bound hs hm p i) hε.2 hB.le hw₂
    (est p R U sol.actual.patch sol.actual.cap i)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.entrance_bands
