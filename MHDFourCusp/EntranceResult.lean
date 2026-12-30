import MHDFourCusp.EntranceRidge

/-!
# Four smooth graphs of strongest compression from one Cauchy datum

All estimates in this theorem refer to regular parts of the actual
greatest development. The times τ are determined by the plane data.
The conclusion does not quantify over putative perturbed cusp times.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}


open MHD.CartesianEnergy (Localized SmallData)

structure StrongCompression (i : Family) (τ : Family → ℝ) (ρ L A B : ℝ)
    (u : Development (perturbedProblem ε ξ)) (f : PressureRows.Chart) : Prop where
  physical : f.u = u.sol
  smooth : ∀ s ∈ interior (Times ε τ i), ∀ y : Y 2,
    let z := event s 0 y
    ContDiffAt ℝ ∞ (ridge f ρ) z ∧ ContDiffAt ℝ ∞ (compression f ρ) z ∧
      ContDiffAt ℝ ∞ (centerX f ρ) z
  periodic : ∀ s ∈ interior (Times ε τ i), ∀ y j,
    let z := event s 0 y
    let v := event s 0 (turn j y)
    ridge f ρ v = ridge f ρ z ∧ compression f ρ v = compression f ρ z ∧
      centerX f ρ v = centerX f ρ z
  labels : ∀ s ∈ interior (Times ε τ i), ∀ y l, |l| < ρ/2 →
    let z := event s l y
    f.graph z ∈ u.dom ∧ Divergence.divB u.sol (f.graph z) = 0 ∧
    ContDiffAt ℝ ∞ f.Φ z ∧
    lower i * (ε*(τ i-s)+l^2) ≤ f.J z ∧ f.J z ≤ upper i * (ε*(τ i-s)+l^2) ∧
    f.J z * pressureGradient u.sol (f.graph z) = ε * Pressure.slope i ∧
    ‖Leading.weight i ε (τ i-s) l • fderiv ℝ u.sol (f.graph z) db - ε • Leading.vector i‖ ≤
      Leading.constant i L ρ * ε * (|l|+ε)
  maximum : ∀ s ∈ interior (Times ε τ i), ∀ y,
    let l := ridge f ρ (event s 0 y)
    let e := event s l y
    Peak f ρ s y l ∧ (∀ m, Peak f ρ s y m → m = l) ∧ |l| < ρ/4 ∧
    Reading.first f e = 0 ∧ (timingData i).curvature/32 < Reading.second f e ∧
    InTube i u τ s y (f.Φ e) ρ A B ∧
    (timingData i).curvature/2*l^2 ≤ Leading.shift i L ρ * ε^2*(τ i-s) ∧
    |f.J e - ε*i.k*(τ i-s)| ≤ Leading.shift i L ρ * ε^2*(τ i-s) ∧
    ‖(τ i-s) • fderiv ℝ u.sol (f.graph e) db - coefficient i rest‖ ≤ Leading.peakCost i L ρ * ε
  entrance : τ i-ε^50 ∈ interior (Times ε τ i) ∧ ∀ y,
    let s := τ i-ε^50
    let l := ridge f ρ (event s 0 y)
    let e := event s l y
    (timingData i).curvature/2*l^2 ≤ Leading.shift i L ρ * ε^52 ∧
    |f.J e - i.k*ε^51| ≤ Leading.shift i L ρ * ε^52 ∧
    ‖ε^50 • fderiv ℝ u.sol (f.graph e) db - coefficient i rest‖ ≤ Leading.peakCost i L ρ * ε

theorem compression_from_data (hN : 6 ≤ N) (hq : 28 ≤ q) :
    ∃ (D r R ρ L ζ F : ℝ) (p P : ℕ) (C A B : Family → ℝ),
      0 < D ∧ 0 < r ∧ R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧
      0 < L ∧ 0 < ζ ∧ 0 < F ∧ 0 < P ∧ (∀ i, 0 < C i ∧ 0 < A i ∧ 0 < B i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d ∧
      ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p T U u ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
          ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
            EntranceStrip N q ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
            StrongCompression i τ ρ L (A i) (B i) u (actualChart u w ρ t) := by
  obtain ⟨D,r,R,ρ,L,ζ,F,p,P,C,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hh⟩ := four_entrances hN hq
  choose A B hA hB hTube using fun i => entrance_tube i hL ρ
  refine ⟨D,r,R,ρ,L,ζ,F,p,P,C,A,B,hD,hr,hR,hρ,hL,hζ,hF,hP,fun i => ⟨hC i,hA i,hB i⟩,?_⟩
  filter_upwards [hh,small_tube hρ.1,Reading.narrow hρ.1 L] with ε he ht hn
  obtain ⟨T,U,τ,a,x,d,h⟩ := he
  refine ⟨T,U,τ,a,x,d,h,fun ξ loc small div => ?_⟩
  obtain ⟨u,hu,hg⟩ := h.simultaneous loc small div
  refine ⟨u,hu,fun i => ?_⟩
  obtain ⟨w,hw,t,g,hδ,_⟩ := hg i
  refine ⟨w,hw,t,g,hδ,rfl,fun _ => Reading.smooth h g hw hn,
    fun _ => Reading.chosen_periodic h g hw hn,?_,?_,h.time.last i,?_⟩
  · intro s hs y l hl
    have h₁ := g.graph_mem hs hl y
    have h₂ := g.shape hw h.threshold h.gain hs hl y
    exact ⟨h₁.1,h₁.2,(g.at_level hs hl y).2.2.1,h₂.1,h₂.2,
      g.signed hs hl y,h.profile g hw hs hl y⟩
  · intro s hs y l e
    have hm := Reading.chosen h g hw hs y
    have hl := inner_label hρ.1 hm.1
    exact ⟨hm,fun _ hv => (Reading.unique h g hw hn hs y).unique hv hm,
      Reading.interior_peak h g hw hn hs hm,(Reading.stationary h g hw hn hs hl y).mpr hm,
      Reading.curvature h g hw hn hs hm,hTube i h g hw ht s hs y l hm,h.peak g hw hs y hm⟩
  · intro y
    exact h.peak_last g hw y (Reading.chosen h g hw (h.time.last i) y)

end MHDFourCusp.Terminal
end
