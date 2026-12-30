import MHDFourCusp.HighTrialCauchy
import MHDFourCusp.HighCollarWordsOnPrefix

/-! The trial estimate is produced from the original Cauchy entrance
data and the usual face and position agreement. It no longer takes an
exterior high-jet estimate as an input. The outer constant is fixed
before choosing the entrance threshold and the amplitude. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem)
open FullBoundary (Development)
open PressureEnergy (Box)
open TerminalTrace (through)
open Compression

set_option maxHeartbeats 1800000 in
theorem high_trial_from_cauchy {i : Family}
    {ρ δ L κ M H O J C Breg V G : ℝ} {n n₀ : ℕ}
    (hr : LowRadius i κ H) (hd : 0 < δ)
    (mc : MassControl i κ (massRadius i ρ L κ M J) C)
    (o : FixedOrder i κ (stateBound i ρ L κ M + 1) J O n₀)
    (hn : n₀ ≤ n) :
    ∃ A₀ ≥ (1:ℝ), ∀ A ≥ A₀, ∀ W > (0:ℝ), ∀ X : ℝ, ∃ C₀ ≥ (1:ℝ), ∀ L₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {R r D F ζ B₀ m₀ : ℝ} {N q p₀ P nRef : ℕ} {T : ℝ → ℝ}
        {C' τ a x : Family → ℝ} {U : PlaneRays.Profile}
        {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
        {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}
        {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
        {K I Z A' B' V' : ℝ} {g : PressureRows.Chart},
      let B := ClockVariation.box ε (τ i) hd
      FourEntrances N q ε D r R ρ L ζ F p₀ P C' T U τ a x d →
      EntranceStrip N q ρ u d w t → PlaneGap ε 1 R ρ L U τ a x i w →
      StrongCompression i τ ρ L A' B' u (actualChart u w ρ t) →
      Arrival N q F p₀ T U u → RegularCost.Reference N ε B₀ m₀ L₀ nRef T U τ x →
      δ ≤ ρ/4 → Dilation.Test i ρ L Breg r ε V' n →
      n+10 ≤ N → 320+206*n ≤ q → (∃ Z, Regional.Control ε Z Breg) →
      L*ε < (fixedSelection i).r →
      HighCell n q ρ δ L κ M K H V G I Z J O n₀ A W X B u w →
      MatchesFace B (chart u w ρ) B g →
      (∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (PressureEnergy.event B.start z)] (chart u w ρ).Φ) →
      g.e = branch i ε →
      TrialEstimate (perturbedProblem ε ξ) B g i ε (2*A) C W n := by
  let E := stateBound i ρ L κ M + 1
  obtain ⟨Aext,hAext,hExterior⟩ :=
    exterior_words_prefix (ρ := ρ) (L := L) (V := Breg) (R₁ := E) hr.toRadius δ hd n
  refine ⟨max 1 Aext,le_max_left _ _,?_⟩
  intro A hLarge W hW X
  have hA : 1 ≤ A := (le_max_left _ _).trans hLarge
  have hOuter : Aext ≤ 2*A := by
    linarith only [((le_max_right (1:ℝ) Aext).trans hLarge),hA]
  have hn₁ : 1 ≤ n := (by decide : 1 ≤ 32).trans (o.size.trans hn)
  obtain ⟨C₀,hC₀,hTrial⟩ := high_trial_from_incoming (V := V) (G := G) (X := X) (Breg := Breg) hr hd hA hW mc o hn
  refine ⟨C₀,hC₀,?_⟩
  intro L₀
  have hhalf : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1/2 :=
    (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono
      fun _ h => h.le
  filter_upwards [hTrial,hExterior L₀,reserve_small i ρ L M J hr.toRadius.pos,hhalf]
    with ε ht hExt hRes hh
  intro R r D F ζ B₀ m₀ N q p₀ P nRef T C' τ a x U d ξ u w t K I Z A' B' V' g B
    h entry hg hp arr ref hw test hN hq hV hflat c face pos eq
  apply ht h entry hg hp hw test (by omega : n+4 ≤ N) hq hV hflat c face eq
  intro t₁ ht₁ hPhys dur hTube hNear _ s hs z hz hz' α hα
  rcases hs.1.eq_or_lt with rfl | hs'
  · rw [(jet_congr (face.state_germ z hz) α).self_of_nhds]
    exact ((c.derivatives.slices (by omega) _ (left_mem_Icc.mpr B.time)) α hα z hz).1.trans
      (by linarith only [hA])
  · let b := through B t₁ ht₁.le
    obtain ⟨k,R',D',tube⟩ := hTube
    have fm : MatchesFace B (chart u w ρ) b g := ⟨face.time,face.cell,face.state_germ⟩
    have reg := c.near_tube fm hNear hh hn₁ hRes tube
    obtain ⟨_,_,hrepr⟩ := hPhys
    exact (hExt h entry hg arr ref hV (by omega : 260 ≤ q) hN hw pos eq t₁ ht₁ hrepr dur reg
      s ⟨hs',hs.2⟩ z hz hz' α ((Hierarchy.mem_positive (by omega : 0 < n)).mp hα).2).trans hOuter

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.high_trial_from_cauchy
