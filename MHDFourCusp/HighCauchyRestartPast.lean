import MHDFourCusp.HighCauchyRaisedRoof
import MHDFourCusp.RestartBufferedLimit

/-! Continue the original MHD development past a candidate endpoint
if its pressure prefixes retain positive spacing and their common
weighted estimates. Only the pressure graph, not the physical
solution, has still to be extended after this step. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.PressureWord
open MHD.PressureWord.TerminalTrace (through)
open PressureEnergy (Box)
open MHD.CartesianEnergy (Arrival perturbedProblem)
open FullBoundary (Development)
open Compression
open scoped ContDiff Topology

set_option maxHeartbeats 2700000 in
theorem actual_physical_restart_past {i : Family} {ρ L V κ H R₁ : ℝ}
    (hSpec : Radius i κ H) (δ : ℝ) (hd : 0 < δ) (m : ℕ) :
    ∃ W > (0:ℝ), ∀ L₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r R F ζ B₀ m₀ : ℝ} {N q p₀ P n₀ n : ℕ} {C' τ a x : Family → ℝ}
      {T : ℝ → ℝ} {U : PlaneRays.Profile} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
      {g : PressureRows.Chart} {D₁ b j A : ℝ},
      let B := ClockVariation.box ε (τ i) hd
      FourEntrances N q ε D r R ρ L ζ F p₀ P C' T U τ a x d →
      EntranceStrip N q ρ u d w t → PlaneGap ε 1 R ρ L U τ a x i w →
      Arrival N q F p₀ T U u → RegularCost.Reference N ε B₀ m₀ L₀ n₀ T U τ x →
      (∃ Z, Regional.Control ε Z V) → 260 ≤ q → m+15 ≤ N → δ ≤ ρ/4 →
      (∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (PressureEnergy.event B.start z)] (chart u w ρ).Φ) →
      g.e = branch i ε →
      B.start < b → b-B.start ≤ 2*ε^50 → m+6+Weights.sob 3 ≤ n →
      0 < j → 0 ≤ A →
      (∀ s ∈ Ioo B.start b, s ∈ physicalPrefixes (perturbedProblem ε ξ) B g) →
      (∀ s, ∀ hs : s ∈ Ioo B.start b,
        Top.Tube (through B s hs.1.le) g id MHD.rest κ R₁ D₁ (fraction i*ε)) →
      (∀ s, ∀ hs : s ∈ Ioo B.start b, Near (through B s hs.1.le) g ε) →
      (∀ s, ∀ hs : s ∈ Ioo B.start b, ∀ t ∈ Icc B.start s,
        j ≤ Top.μ (through B s hs.1.le) g t) →
      (∀ s, ∀ hs : s ∈ Ioo B.start b, ∀ t ∈ Icc B.start s,
        Hierarchy.sliceSup (through B s hs.1.le) g n A t) →
      let Lx := w.Φ (B.start,B.lo 0)-W/4
      let Rx := w.Φ (B.start,B.hi 0)+W/4
      ∃ h > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ s ∈ Icc b (b+h), ∀ x ∈ Icc Lx Rx, ∀ y : FullAtlas.Y 2,
        let p := FullAtlas.event s x y
        p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧
          (∀ α : Word, α.length ≤ m → ‖jet α (scaledField ε u.sol) p‖ ≤ C) := by
  obtain ⟨K,hBall,hSpeed⟩ := CollarRoof.common_exterior_ball
  let η := K/2
  have hη : 0 < η := half_pos hBall.pos
  have hηK : η ≤ K := by dsimp [η]; linarith only [hBall.pos]
  have hΩ : Metric.ball MHD.rest η ⊆ MHD.Ω := fun p hp =>
    (hBall.safe p (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hp).le.trans hηK))).1
  obtain ⟨W₀,hW₀,_,C₀,hC₀,hBand⟩ :=
    cauchy_prefix_restart_band (ρ := ρ) (L := L) (V := V) (R₁ := R₁) hSpec δ hd (m+6)
  obtain ⟨W₁,hW₁,hRoof⟩ := cauchy_prefix_raised_roof (ρ := ρ) (L := L) (V := V)
    (R₁ := R₁) hSpec δ hd (show 0 < η/4 by positivity)
  let W := min W₀ W₁
  have hW : 0 < W := lt_min hW₀ hW₁
  have hW0 : W ≤ W₀ := min_le_left _ _
  have hW1 : W ≤ W₁ := min_le_right _ _
  refine ⟨W,hW,fun L₀ => ?_⟩
  filter_upwards [hBand L₀,hRoof L₀,Ioc_mem_nhdsGT (lt_min zero_lt_one (show 0 < η/4 by positivity))]
    with ε hBand hRoof he
  intro D r R F ζ B₀ m₀ N q p₀ P n₀ n C' τ a x T U d ξ u w t g D₁ b j A B
    h entry hg arr ref hV hq hN hw hpos heq hb hDur hOrder hj hA hPhys hTube hNear hFloor hSup Lx Rx
  have hs₀ : 0 < B.start :=
    (by norm_num : (0:ℝ)<73).trans_le
      ((h.ready.formation.late i).trans
        (h.time.control (interior_subset (h.time.last i))).1.1.le)
  have hBand' := hBand (D₁ := D₁) h entry hg arr ref hV hq (by omega) hw hpos heq
  have hRoof' := hRoof (D₁ := D₁) h entry hg arr ref hV hq (by omega) hw hpos heq
  obtain ⟨region,_,_⟩ := hSpec.region he.1 R₁
  have reg : ∀ w ∈ rangeSet κ R₁, (symbols g.e).RegularAt w := by
    rw [heq]
    exact fun w hw => region.smooth w (region.inside hw)
  let r₀ := W/16
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  refine buffered_physical_limit (r := r₀) (L := Lx) (R := Rx) he.1
    (he.2.trans (min_le_left _ _)) hη (he.2.trans (min_le_right _ _))
    hηK hBall hΩ hr₀ hC₀ hs₀ hb hOrder u arr.greatest (hSpeed ε ξ)
    (j := j) (A := A) hj hA region.compact reg hPhys hTube
    (fun s hs t ht z hz => in_range ((hTube s hs).close t ht z hz) ((hTube s hs).bounded t ht z hz))
    hFloor hSup ?_ ?_
  · intro s hs x hx
    let b' := (s+b)/2
    have hb' : b' ∈ Ioo B.start b := by dsimp [b']; exact
      ⟨by linarith only [hs.1,hs.2],by linarith only [hs.2]⟩
    have hs' : s < b' := by dsimp [b']; linarith only [hs.2]
    have len : b'-B.start ≤ 2*ε^50 := by linarith only [hb'.2,hDur]
    obtain ⟨hP,hS,hDom,hBall',hCore⟩ :=
      hRoof' b' hb'.1 (hPhys b' hb') len (hTube b' hb') (hNear b' hb')
    refine ⟨_,hP,hS,?_,hDom,hBall'⟩
    intro y hy
    have hn := abs_le.mp hy
    dsimp only [r₀] at hn
    try dsimp only [Lx,Rx] at hx
    exact hCore s ⟨hs.1.le,hs'⟩ y
      ⟨by linarith only [hx.1,hn.1,hW1,hW],by linarith only [hx.2,hn.2,hW1,hW]⟩
  · intro s hs x hx y hy
    try dsimp only [Lx,Rx,r₀] at hx
    have len : s-B.start ≤ 2*ε^50 := by linarith only [hs.2,hDur]
    obtain ⟨inside,outside,hsmooth⟩ :=
      hBand' s hs.1 (hPhys s hs) len (hTube s hs) s ⟨hs.1,le_rfl⟩ y hy
    have hh := (inside x ⟨by linarith only [hx.1,hW0,hW],
      by linarith only [hx.2,hW0,hW]⟩).2
    rcases hh with hh|hh
    · exact Or.inl hh
    · exact Or.inr ⟨hsmooth x hh,outside x hh⟩

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.actual_physical_restart_past
