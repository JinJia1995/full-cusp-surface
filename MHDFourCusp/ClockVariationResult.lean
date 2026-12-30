import MHDFourCusp.ClockVariationTube
import MHDFourCusp.PressureTopWeight

/-!
# Four short pressure cells from the same Cauchy datum

The constants, the common pressure radius and the two transverse
periods are fixed before ε. The rate and width of the time interval
depend on ε. The conclusion supplies the clock for the top order
energy and its entrance scale in each of the four cells.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem Localized SmallData)
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (level μ dJ)
open scoped ContDiff

variable {N q : ℕ}

/-- Apply the three spacing tests of the top order multiplier on any
admissible prefix, leaving the bounds on the other fields separate. -/
theorem TubeBounds.tube {ε ρ L K r R D : ℝ} {τ : Family → ℝ} {i : Family}
    {b : Box} {f : PressureRows.Chart} {cut : ℝ → ℝ} {v : State}
    (h : TubeBounds ε ρ L K i τ b f) (hs : PressureWord.Strip b f cut)
    (hc : b.On (fun x => dist (f.args x) (v,0) ≤ r))
    (hb : b.On (fun x => ‖PressureWord.state f x‖ ≤ R))
    (hd : b.On (fun x => ∀ j, ‖PressureWord.gradient (PressureWord.state f) x j‖ ≤ D)) :
    PressureWord.Top.Tube b f cut v r R D (fraction i * ε) :=
  ⟨hs,h.clock.rate,hc,hb,hd,h.upper,h.falls,h.narrow⟩

theorem cells_from_data (hN : 6 ≤ N) (hq : 28 ≤ q) :
    ∃ (D r R ρ δ L ζ F : ℝ) (p₀ P : ℕ) (C A B K : Family → ℝ),
      0 < D ∧ 0 < r ∧ R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧
      0 < L ∧ 0 < ζ ∧ 0 < F ∧ 0 < P ∧ (∀ i, 0 < C i ∧ 0 < A i ∧ 0 < B i ∧ 0 < K i) ∧
      δ ≤ ρ/4 ∧ ∃ hd : 0 < δ,
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d ∧
      ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
          ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
            let f := actualChart u w ρ t
            EntranceStrip N q ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
            StrongCompression i τ ρ L (A i) (B i) u f ∧
            Rates ε ρ (K i) τ i f ∧
            TubeBounds ε ρ L (K i) i τ (box ε (τ i) hd) f ∧
            ∀ b, Fits ε (τ i) δ b → TubeBounds ε ρ L (K i) i τ b f := by
  obtain ⟨D,r,R,ρ,L,ζ,F,p₀,P,C,A,B,K,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hh⟩ :=
    from_data hN hq
  obtain ⟨δ,hd,hd',hs⟩ := choose_radius hρ.1 hL K
  refine ⟨D,r,R,ρ,δ,L,ζ,F,p₀,P,C,A,B,K,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hd',hd,?_⟩
  filter_upwards [hh,hs] with ε he hc
  obtain ⟨T,U,τ,a,x,d,h,hu⟩ := he
  refine ⟨T,U,τ,a,x,d,h,fun ξ loc size div => ?_⟩
  obtain ⟨u,ha,hf⟩ := hu ξ loc size div
  refine ⟨u,ha,fun i => ?_⟩
  obtain ⟨w,hg,t,g,ht,hv,hk⟩ := hf i
  exact ⟨w,hg,t,g,ht,hv,hk,tube_bounds (hc i) (box_fits h.time.pos (τ i) hd) hv hk,
    fun _ hb => tube_bounds (hc i) hb hv hk⟩

end MHDFourCusp.Terminal.ClockVariation
end
