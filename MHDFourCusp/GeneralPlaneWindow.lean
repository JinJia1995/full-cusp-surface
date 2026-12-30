import MHDFourCusp.GeneralEndpoint
import MHDFourCusp.OpenEndpoint

/-!
# Realize the comparison window for every background simultaneously

Use the actual lower error from the compact control. Its two smallness
inequalities also give the truncation test on any extended region.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Localization FirstContact

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D A E δ r : ℝ}

theorem comparison_windows (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D ≤ A) (hE : 0 ≤ E) (hδ : 0 < δ) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i p, let d := timingData (hb p) (hm p) i
      ∃ w : FirstContact.Window, w.left = d.time ε - δ ∧
        w.band = Icc (d.a₀-r) (d.a₀+r) ∧ w.inside = Ioo (d.a₀-r) (d.a₀+r) ∧
        ∀ T R J X, d.Region (Icc (-A) A) E δ r ε T R J X → Truncation w T R J := by
  obtain ⟨η,L,hη,_,base⟩ := control hb hc hs hm hf (S := Icc (-A) A)
    isCompact_Icc (convex_Icc _ _) (Icc_subset_Icc (neg_le_neg ha) ha)
  let d := fun i p => timingData (hb p) (hm p) i
  have t := timing_continuous hb hc hs hm hf
  have curv (i) : Continuous fun p => (d i p).curvature :=
    Endpoint.curvature_cont (d := d i) (timing_jets hb hc hs hm hf i).1
      (label_continuous hb hc hs hm hf i) (t i).1
  have all := eventually_all.mpr fun i =>
    Endpoint.windows (d := d i) (t i).1 (t i).2.2.1 (t i).2.2.2.2 (curv i) hη hδ hr L L E
  filter_upwards [all,self_mem_nhdsWithin] with ε h he i p
  have hε : 0 < ε := he
  obtain ⟨h₁,h₂,_,_⟩ := h i p
  have c := (base i p).1
  exact ⟨⟨(d i p).time ε,(d i p).a₀,δ,r,ε,(d i p).k,η/2,(d i p).lowerCost η L E δ,
      hr,hε,(d i p).k_pos,half_pos hη,c.lower_nonneg hE hδ.le,h₁,h₂⟩,rfl,rfl,rfl,
    fun _ _ _ _ => c.truncate_at hE hδ hr hε h₁ h₂⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.comparison_windows
