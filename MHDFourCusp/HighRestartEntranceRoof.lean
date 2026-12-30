import MHDFourCusp.HighCollarCenteredSlice

/-! The old regular-arrival roof contains the full entrance band,
not only its two exterior pieces. This supplies the attachment
margin for a raised roof in a positive-spacing restart. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.Pressure Regional
open FullBoundary (Development)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureRows (Selection)
variable {ε D r R ρ L F ζ δ : ℝ} {N q p₀ P : ℕ}
  {C τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile} {i : Family}
  {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i}
  {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

theorem old_roof_over_full_entrance (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) {s W : ℝ} (hs : s ∈ Times ε τ i)
    (hW : W ≤ lo i*δ^3/64) :
    ∀ X ∈ Icc (w.Φ (s,-δ)-W) (w.Φ (s,δ)+W),
      s < RegularCost.lowered T (ε^50/2) X := by
  intro X hX
  have hb := plane_collar_buffers h g hg hd hw hs
  have hρ := g.size.1
  have hsub : Icc (-(5*δ/4)) (5*δ/4) ⊆ Icc (-ρ) ρ := by
    intro b hb
    exact ⟨by linarith only [hb.1,hw,hρ],by linarith only [hb.2,hw,hρ]⟩
  obtain ⟨l,hl,heq⟩ := intermediate_value_Icc
    (show -(5*δ/4) ≤ 5*δ/4 by linarith only [hd]) ((g.position_cont hs).mono hsub)
    (show X ∈ Icc (w.Φ (s,-(5*δ/4))) (w.Φ (s,5*δ/4)) from
      ⟨by linarith only [hb.1,hW,hX.1],by linarith only [hb.2.2.2,hW,hX.2]⟩)
  obtain ⟨_,hRoof,_⟩ := h.inside h.time w hs g.size.2 (abs_le.mpr (hsub hl)) (fun _ => 0)
  have hR : Cartesian.time 2 (FullAtlas.event s (w.Φ (s,l)) (fun _ => 0)) <
      RegularCost.lowered T (ε^50/2)
        (Cartesian.longitudinal 2 (FullAtlas.event s (w.Φ (s,l)) (fun _ => 0))) := hRoof.2
  simpa only [FullAtlas.time_event,FullAtlas.long_event,heq] using hR

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.old_roof_over_full_entrance
