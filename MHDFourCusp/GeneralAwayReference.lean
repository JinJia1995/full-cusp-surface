import MHDFourCusp.GeneralReferenceFields
import MHDFourCusp.GeneralAwayDerivatives
import MHDFourCusp.GeneralAwayGap

/-!
# Sharper derivative costs outside all contact centers on any buffered plane
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile Background X α)
open PlaneFlow (Below Point)
open RegularCost (size majorant)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ}

theorem away_reference (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (c : PlaneBounds) (hs : ∀ p y, c.D < |y| → φ p y = 0) (N : ℕ) :
    ∃ H > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ρ t y x l R G U,
      PlaneResult (b p) (φ p) ε ρ c (timingData (hb p) (hm p)) t y x l R G U →
      ∀ T V, Patch (b p) (φ p) ε T V → ∀ z, Below T z → Buffered G ε z →
        (∀ i, ε^7 ≤ |z.2-x i|) → ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k V z‖ ≤ H*(ε^(36*k))⁻¹ := by
  obtain ⟨_,h₀,_,hl,_,hr,_⟩ := c.positive
  obtain ⟨hd,ha,ht⟩ := c.scales
  obtain ⟨r,hpos,compact,_,hz,cover⟩ := convex_tube
  let K := Metric.cthickening r (background '' fields)
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  let h := fun p => (hm p).profile
  have ray := separate_rays hb hc hm hf c hs
  obtain ⟨C,hC,mix⟩ := regular_estimates hb hc h hf hd hs N (n := 3) (by decide)
    (by norm_num; exact ha) ht hl.le
  obtain ⟨F,_,hF,_,start⟩ := windows hb hc h hf hs N compact ho h₀
  have capB := capped_background hb hc h hf hd hs compact hz hpos cover hl.le
  let Q := max C (2*F)
  have hQ : 0 < Q := hC.trans_le (le_max_left _ _)
  obtain ⟨H,hH,high⟩ := away_derivatives N compact ho hQ
  refine ⟨H,hH,?_⟩
  filter_upwards [ray,mix,start,capB,Ioo_mem_nhdsGT zero_lt_one] with ε rays jets init safe he
    p ρ t y x l R G U plane T V patch z live gap away
  have he' : 0 < ε := he.1
  have upper := (le_add_of_nonneg_right (half_pos (pow_pos he' 50)).le).trans
    (gap.2.trans (plane.envelope.graph.bounds z.2).2)
  obtain ⟨slope,pos,data₀,sol,sm⟩ := patch
  obtain ⟨bg,pos',keep⟩ := safe p T V slope pos data₀ sol sm
  have below := keep z live upper
  have j := jets p T V slope pos data₀ sol sm z live upper
  have localCost : AwayControl N ε Q V z := by
    rcases le_total z.1 c.s with early | late
    · have e := (init p _ V bg pos' data₀).all below early
      exact Or.inl (fun i k hk => (e i k hk).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) he'.le))
    by_cases out : Bootstrap.Exterior (α V) c.A z
    · have smal : ε^3 ≤ ε := pow_le_of_le_one he'.le he.2.le (by decide)
      exact Or.inl (fun i k hk => ((j.2.2.2 late).1 out i k hk).trans
        (mul_le_mul (le_max_left _ _) smal (pow_pos he' _).le hQ.le))
    unfold Bootstrap.Exterior at out
    push_neg at out
    obtain ⟨i,label⟩ := out
    have cost := rays p _ _ _ _ _ _ _ _ plane
    exact Or.inr ⟨i,plane.away_spacing he' cost ⟨slope,pos,data₀,sol,sm⟩ bg live below gap late label.le (away i),
      (((j.2.2.2 late).2 i label.le).2.mono he'.le (le_max_left _ _))⟩
  exact high (Ioo_subset_Ioc_self he) bg below localCost

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.away_reference
