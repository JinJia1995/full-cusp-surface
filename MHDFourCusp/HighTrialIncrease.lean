import MHDFourCusp.PrefixTrialEstimateWithCollar
import MHDFourCusp.HighNearJetsTube

/-! The conditional TrialEstimate can now be formed from its ordinary
physical exterior collar estimate. The Increase field is not supplied
as an assumption. The entrance data retain the strict signs and the
squared weak residuals from the incoming Cauchy comparison. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open MHD.CartesianEnergy (perturbedProblem)
open FullBoundary (Development)
open PressureEnergy (Box)
open TerminalTrace (through)
open Compression

theorem MassControl.restrict_radius {i : Family} {κ R₁ R₂ C : ℝ}
    (h : MassControl i κ R₂ C) (hR : R₁ ≤ R₂) : MassControl i κ R₁ C := by
  refine ⟨h.one,?_⟩
  intro b q cut ν δ c L E D c₀ ε he hu eq tube bound hk N t ht
  exact h.compare he hu eq tube bound
    (fun s hs z hz => enlarge_range (hk s hs z hz) hR) N t ht

theorem high_trial_with_collar {i : Family}
    {ρ δ L κ M H J O A W A₁ j C C₀ m G₁ : ℝ} {n n₀ : ℕ}
    (hr : LowRadius i κ H) (hd : 0 < δ) (hA : 1 ≤ A) (hW : 0 < W)
    (mc : MassControl i κ (massRadius i ρ L κ M J) C)
    (o : FixedOrder i κ (stateBound i ρ L κ M + 1) J O n₀)
    (hn : n₀ ≤ n) (ha : 0 < A₁) (hj : 0 < j) (hm : 0 < m) (hG : 0 < G₁) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {R K V G I Z X : ℝ} {q : ℕ} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
        {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
        {w : Reference ε 1 R U τ a x i} {g : PressureRows.Chart},
      let B := ClockVariation.box ε (τ i) hd
      HighCell n q ρ δ L κ M K H V G I Z J O n₀ A W X B u w →
      PressureTrace i B (chart u w ρ) ε (stateBound i ρ L κ M + 1) A₁ →
      InitialSigns B (chart u w ρ) G₁ m →
      B.On (fun x => ∀ α : Word, α.length ≤ 13 →
        ‖(jet α (state (chart u w ρ)) x).2.2‖ ≤ (C₀+1)*ε^2) →
      MatchesFace B (chart u w ρ) B g → g.e = branch i ε →
      (∀ t, ∀ ht : B.start < t, t ∈ physicalPrefixes (perturbedProblem ε ξ) B g →
        t-B.start ≤ 2*ε^50 →
        (∃ r R D, Top.Tube (through B t ht.le) g id rest r R D (fraction i*ε)) →
        Near (through B t ht.le) g ε →
        (∀ s ∈ Icc B.start t, ε^2 * Hierarchy.direct B g n s ≤ 2*ceiling C W) →
        Closing.Collar (through B t ht.le) g n j (2*A)) →
      TrialEstimate (perturbedProblem ε ξ) B g i ε (2*A) C W n := by
  let E := stateBound i ρ L κ M + 1
  have mc' : MassControl i κ (E+1) C :=
    mc.restrict_radius (le_max_left _ _)
  have hr' : 0 ≤ 2*ceiling C W := by unfold ceiling; have hc := zero_le_one.trans mc.one; positivity
  have hN32 : 32 ≤ n := o.size.trans hn
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1/2 :=
    (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ h => h.le
  filter_upwards [fixed_trial_increase (R := E) (D := A+1) (D₂ := A+1)
    (A := A₁) (F := 2*A) (K := 2*ceiling C W) (L := A+1) (C₀ := C₀)
    hr o mc' hd hW (by linarith only [hA]) (by linarith only [hA])
    hr.toRadius.bound hn hG hm hj hr',
    reserve_small i ρ L M J hr.toRadius.pos, hsmall, Ioc_mem_nhdsGT zero_lt_one]
    with ε hinc hreserve hhalf he
  intro R K V G I Z X q τ a x U ξ u w g B c trace signs res face eq collar t ht hphys dur tube near raw
  let b := through B t ht.le
  have hm' : MatchesFace B (chart u w ρ) b g := ⟨face.time,face.cell,face.state_germ⟩
  obtain ⟨r,R',D',tube'⟩ := tube
  have reg := c.near_tube hm' near hhalf (by omega : 1 ≤ n) hreserve tube'
  have sec := c.near_second hm' near hhalf (by omega : 2 ≤ n)
  have low := c.near_low hm' near hhalf
  have residual : b.On (fun x => ∀ α : Word, α.length ≤ 13 →
      ‖(jet α (state g) x).2.2‖ ≤ (C₀+3)*ε^2) := by
    simpa only [show C₀+1+2 = C₀+3 by ring] using
      hm'.residual_near₂ near he.1.le he.2 (by decide : 13 ≤ 13) res
  have hf := trace.transfer hm'
  have hs := signs.transfer hm' rfl rfl
  have lo : ∀ s ∈ Icc b.start b.stop, Sobolev.Low b g (A+1) s := by
    intro s hs α hα hα' z hz
    exact c.near_word hm' near hhalf α hα' (hα'.trans (by omega)) s hs z hz
  have raw' : ∀ s ∈ Icc b.start b.stop, ε^2 * Hierarchy.direct b g n s ≤ 2*ceiling C W := raw
  have initial := (c.initial_test (by omega) he.2 (show A ≤ 2*A by linarith only [hA]) face eq t ht.le tube'.smooth).1
  have col := collar t ht hphys dur ⟨r,R',D',tube'⟩ near raw
  have hen : Top.Envelope g.e rest κ H := by rw [eq]; exact hr.toRadius.envelope ε
  have increase := hinc (b := b) (f := g) (v := id) rfl rfl rfl eq reg sec hf hs near low hen residual lo raw' initial col
  exact ⟨col.sob (right_mem_Icc.mpr ht.le),increase⟩

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.high_trial_with_collar
