import MHDFourCusp.GeneralEndpointWindow

/-!
# One terminal expansion for the admissible compact physical family

The label radius and a single error constant are fixed jointly for
the four magnetosonic families. The amplitude threshold can depend
on the chosen smaller radius but never on the parameter or region.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7800
namespace MHDFourCusp.MHD.General
open Set Filter Topology Localization
open scoped ContDiff
noncomputable section

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D A E δ : ℝ}

theorem compact_endpoint (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D ≤ A) (hE : 0 ≤ E) (hδ : 0 < δ) :
    ∃ r₀ > (0:ℝ), ∃ C > (0:ℝ), ∀ r > (0:ℝ), r ≤ r₀ →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i p T U J X v G W,
        let d := timingData (hb p) (hm p) i
        let g := genuine i (background (b p))
        d.JetRegion (Icc (-A) A) E δ r g ε T U J X v G W →
          ∃ a', d.Cusp δ r g ε T C J X v G a' := by
  obtain ⟨η,L,hη,_,base⟩ := control hb hc hs hm hf (S := Icc (-A) A)
    isCompact_Icc (convex_Icc _ _) (Icc_subset_Icc (neg_le_neg ha) ha)
  have t := timing_continuous hb hc hs hm hf
  have j := timing_jets hb hc hs hm hf
  exact Endpoint.family (d := fun i p => timingData (hb p) (hm p) i)
    (g := fun i p => genuine i (background (b p))) (L := L)
    isCompact_Icc (convex_Icc _ _) hη (fun i p => (base i p).1)
    (fun i p => genuine_ne i (background_oblique (hb p)))
    (genuine_continuous hb hc) (fun i => (t i).2.1) (label_continuous hb hc hs hm hf)
    (fun i => (t i).1) (fun i => (t i).2.2.1) (fun i => (t i).2.2.2.2)
    (fun i => (j i).1) (fun i => (j i).2.1) (fun i => (j i).2.2.1) hE hδ

theorem uniform_endpoint (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : 17*D+1 ≤ A) (hE : 0 ≤ E) (hδ : 0 < δ) :
    ∃ r₀ > (0:ℝ), ∀ r > (0:ℝ), r ≤ r₀ → ∃ C > (0:ℝ),
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i p T U J X v G W,
        let d := timingData (hb p) (hm p) i
        let g := genuine i (background (b p))
        d.JetRegion (Icc (-A) A) E δ r g ε T U J X v G W →
          ∃ a', d.Cusp δ r g ε T C J X v G a' := by
  obtain ⟨r₀,hr₀,C,hC,h⟩ := compact_endpoint (A := A) hb hc hm hf hd hs
    (by linarith only [hd,ha]) hE hδ
  exact ⟨r₀,hr₀,fun r hr hr' => ⟨C,hC,h r hr hr'⟩⟩

end
end MHDFourCusp.MHD.General
#print axioms MHDFourCusp.MHD.General.compact_endpoint
#print axioms MHDFourCusp.MHD.General.uniform_endpoint
