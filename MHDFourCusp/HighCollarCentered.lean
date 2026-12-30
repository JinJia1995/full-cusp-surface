import MHDFourCusp.HighCollarSlabData

/-! Use one fixed-width translated initial slab for each exterior
point, rather than one variable cutoff for the entire band. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional
open Cusp.FullAtlas
open FullBoundary (Development)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
variable {ε D r R ρ L F ζ δ : ℝ} {N q p₀ P : ℕ}
  {C τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile} {i : Family}
  {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}
  {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

theorem centered_plane_slab
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) {s l : ℝ} (hs : s ∈ Times ε τ i)
    (hl : δ/2 ≤ |l|) (hL : |l| ≤ δ) :
    let a := w.Φ (s,l)
    let h₀ := lo i*δ^3/64
    ∀ X ∈ Icc (a-h₀) (a+h₀),
      X ∈ Icc (w.Φ (s,-(5*δ/4))) (w.Φ (s,-(δ/4))) ∨
      X ∈ Icc (w.Φ (s,δ/4)) (w.Φ (s,5*δ/4)) := by
  have hρ := g.size.1
  have hsub : Icc (-(5*δ/4)) (5*δ/4) ⊆ Icc (-ρ) ρ := by
    intro v hv
    exact ⟨by linarith only [hv.1,hw,hρ],by linarith only [hv.2,hw,hρ]⟩
  have hb := plane_collar_buffers h g hg hd hw hs
  have mono := (g.position_strict hs).monotoneOn
  have h₁ := abs_le.mp hL
  have hll : l ∈ Icc (-ρ) ρ := hsub ⟨by linarith only [h₁.1,hd],by linarith only [h₁.2,hd]⟩
  dsimp only at hb ⊢
  intro X hx
  rw [le_abs] at hl
  rcases hl with hl|hl
  · right
    have a₁ : w.Φ (s,δ/2) ≤ w.Φ (s,l) :=
      mono (hsub ⟨by linarith only [hd],by linarith only [hd]⟩) hll hl
    have a₂ : w.Φ (s,l) ≤ w.Φ (s,δ) :=
      mono hll (hsub ⟨by linarith only [hd],by linarith only [hd]⟩) h₁.2
    exact ⟨by linarith only [a₁,hb.2.2.1,hx.1],by linarith only [a₂,hb.2.2.2,hx.2]⟩
  · left
    have a₁ : w.Φ (s,-δ) ≤ w.Φ (s,l) :=
      mono (hsub ⟨by linarith only [hd],by linarith only [hd]⟩) hll h₁.1
    have a₂ : w.Φ (s,l) ≤ w.Φ (s,-(δ/2)) :=
      mono hll (hsub ⟨by linarith only [hd],by linarith only [hd]⟩) (by linarith only [hl])
    exact ⟨by linarith only [a₁,hb.1,hx.1],by linarith only [a₂,hb.2.1,hx.2]⟩

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.centered_plane_slab
