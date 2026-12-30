import MHDFourCusp.GeneralAwayCompact
import MHDFourCusp.GeneralAwayPosition
import MHDFourCusp.GeneralEntranceRays

/-!
# A common lower spacing outside the four physical contact neighborhoods
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneFlow (Below Point)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ}
    {c : PlaneBounds} {D : ℝ}

theorem separate_rays (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n)) (c : PlaneBounds)
    (hs : ∀ p x, c.D < |x| → φ p x = 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ρ t y x l R G U,
      PlaneResult (b p) (φ p) ε ρ c (timingData (hb p) (hm p)) t y x l R G U →
      ∀ i u z, c.s ≤ u → u < t i → |z| ≤ c.A → ε^7 ≤ |X U i (u,z)-x i| →
        ε^18 ≤ spacing (X U i) (u,z) := by
  obtain ⟨hd,ha,ht⟩ := c.scales
  obtain ⟨_,h₀,_,hl,_,hr,_⟩ := c.positive
  obtain ⟨E,_,B,hB,rates⟩ := terminal_rays hb hc hm hf hd hs ha ht hl.le
  obtain ⟨F,hF,ray⟩ := ray_reserve hb hc hm hf hd hs ha ht hl hr
  have width : ∀ᶠ ε in 𝓝 (0:ℝ), c.C*ε+ε^8 < c.A-c.D := by
    apply (show ContinuousAt (fun e : ℝ => c.C*e+e^8) 0 by fun_prop).eventually_lt continuousAt_const
    simpa using (show 0 < c.A-c.D by linarith only [ha,hd])
  have late : ∀ᶠ ε in 𝓝 (0:ℝ), c.C*ε+F*ε^17 < 1 := by
    apply (show ContinuousAt (fun e : ℝ => c.C*e+F*e^17) 0 by fun_prop).eventually_lt continuousAt_const
    norm_num
  have size : ∀ᶠ ε in 𝓝 (0:ℝ), B*ε+2*F*ε^10 < 1 := by
    apply (show ContinuousAt (fun e : ℝ => B*e+2*F*e^10) 0 by fun_prop).eventually_lt continuousAt_const
    norm_num
  filter_upwards [width.filter_mono nhdsWithin_le_nhds,late.filter_mono nhdsWithin_le_nhds,
    size.filter_mono nhdsWithin_le_nhds,labels_short hb hc hm hf c hs E,rates,ray,
    self_mem_nhdsWithin] with ε wide time small labels jet price he p ρ t y x l R G U g i u z
      hu ht' hz away
  have hp : u ∈ Ico 0 (t i) := ⟨(h₀.trans_le hu).le,ht'⟩
  have use := fun w hw => jet p R U g.actual.patch g.actual.cap i (u,w)
    ((g.actual.face i).attained u w hp hw) hu hw
  have reserve := price p _ _ _ _ _ _ _ _ _ g.actual i u z hu ht' hz
  by_contra! tiny
  exact not_lt_of_ge away (g.small_position he hp (label_bound hs hm p i) hB.le hF
    wide.le time.le small (labels i p).1 (fun w hw => spacing_bound (use w hw).2.1)
    reserve (fun h => (labels i p).2 u z _ hz h (use z hz).2.2.1 tiny) tiny)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.separate_rays
