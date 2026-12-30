import MHDFourCusp.HighTrialIncrease
import MHDFourCusp.HighCollarSpacing
import MHDFourCusp.HighTrialFour
import MHDFourCusp.HighTrialFace

/-! Retain precisely the incoming estimates used by the actual trial
proof. This avoids imposing any additional amplitude-dependent
condition on the perturbation. Only exterior high jets remain. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open FullBoundary (Development)
open PressureEnergy (Box)
open TerminalTrace (through)
open Compression

theorem high_trial_from_incoming {i : Family}
    {ρ δ L κ M H O J A W X C V G Breg : ℝ} {n n₀ : ℕ}
    (hr : LowRadius i κ H) (hd : 0 < δ) (hA : 1 ≤ A) (hW : 0 < W)
    (mc : MassControl i κ (massRadius i ρ L κ M J) C)
    (o : FixedOrder i κ (stateBound i ρ L κ M + 1) J O n₀)
    (hn : n₀ ≤ n) :
    ∃ C₀ ≥ (1:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {R r D F ζ : ℝ} {N q p₀ P : ℕ} {T : ℝ → ℝ}
        {C' τ a x : Family → ℝ} {U : PlaneRays.Profile}
        {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
        {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}
        {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
        {K I Z A' B' V' : ℝ} {g : PressureRows.Chart},
      let B := ClockVariation.box ε (τ i) hd
      FourEntrances N q ε D r R ρ L ζ F p₀ P C' T U τ a x d →
      EntranceStrip N q ρ u d w t → PlaneGap ε 1 R ρ L U τ a x i w →
      StrongCompression i τ ρ L A' B' u (actualChart u w ρ t) →
      δ ≤ ρ/4 →
      Dilation.Test i ρ L Breg r ε V' n →
      n+4 ≤ N → 320+206*n ≤ q → (∃ Z, Regional.Control ε Z Breg) →
      L*ε < (fixedSelection i).r →
      HighCell n q ρ δ L κ M K H V G I Z J O n₀ A W X B u w →
      MatchesFace B (chart u w ρ) B g → g.e = branch i ε →
      (∀ t, ∀ ht : B.start < t, t ∈ physicalPrefixes (perturbedProblem ε ξ) B g →
        t-B.start ≤ 2*ε^50 →
        (∃ r R D, Top.Tube (through B t ht.le) g id rest r R D (fraction i*ε)) →
        Near (through B t ht.le) g ε →
        (∀ s ∈ Icc B.start t, ε^2 * Hierarchy.direct B g n s ≤ 2*ceiling C W) →
        ∀ s ∈ Icc B.start t, ∀ z ∈ Icc B.lo B.hi,
          B.weight z < 1 ∨ B.slope z ≠ 0 →
          ∀ α ∈ Hierarchy.positive n, ‖jet α (state g) (PressureEnergy.event s z)‖ ≤ 2*A) →
      TrialEstimate (perturbedProblem ε ξ) B g i ε (2*A) C W n := by
  obtain ⟨C₀,hC₀,test⟩ := Dilation.residual_test₂ i ρ L Breg 13
  let m := δ*(Linearized.timingData i).curvature/8
  let G₁ := 2*(Linearized.timingData i).curvature
  let j := lower i*δ^2/8
  have hm : 0 < m := div_pos (mul_pos hd (Linearized.timingData i).curvature_pos) (by norm_num)
  have hG₁ : 0 < G₁ := mul_pos (by norm_num) (Linearized.timingData i).curvature_pos
  have hj : 0 < j := div_pos (mul_pos (lower_pos i) (pow_pos hd 2)) (by norm_num)
  have hN₀ : 32 ≤ n := o.size.trans hn
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [high_trial_with_collar (C₀ := C₀) hr hd hA hW mc o hn
    (show 0 < max 1 J from zero_lt_one.trans_le (le_max_left _ _)) hj hm hG₁,
    test, thin i ρ L hd, tiny_shift i L ρ, reserve_small i ρ L M J hr.toRadius.pos,
    collar_gap_eventually i δ hd,Ioc_mem_nhdsGT zero_lt_one]
    with ε htrial hres hthin hshift hreserve hgap he
  intro R r D F ζ N q p₀ P T C' τ a x U d ξ u w t K I Z A' B' V' g B h entrance hg hp hw
    test' hN hq hV hflat c face eq outer
  have fit := box_fits he.1 (τ i) hd
  have floor := label_face h entrance hg hw fit
  have trace := c.pressure_trace he.1 he.2 hreserve floor hshift
  have signs := InitialSigns.of_incoming h entrance hg hthin hd hw hp fit c.toFixedCell.toIncoming
  have res := test'.applyResidual₂_le hres (by omega : 13 ≤ n) h entrance hg hN hq hV hflat hw fit c.toFixedCell.toIncoming.toCell
  apply htrial (K := K) (V := V) (G := G) (I := I) (Z := Z) (X := X) (q := q) c trace signs res face eq
  intro t₁ ht hphys dur tube near raw
  let b := through B t₁ ht.le
  obtain ⟨r',R',D',tube'⟩ := tube
  have hmatch : MatchesFace B (chart u w ρ) b g := ⟨face.time,face.cell,face.state_germ⟩
  have htrace := trace.transfer hmatch
  have gap := collar_gap hd (show b.χ = cutoff δ from rfl) near tube'.toStrip htrace.floor hgap
  intro s hs z hz hcut
  exact ⟨gap s hs z hz hcut,outer t₁ ht hphys dur ⟨r',R',D',tube'⟩ near raw s hs z hz hcut⟩

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.high_trial_from_incoming
