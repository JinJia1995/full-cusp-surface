import MHDFourCusp.HighCauchyRestartPast
import MHDFourCusp.PressureRestartPositionLimit
import MHDFourCusp.PressureRestartEndpoint

/-! Construct the local pressure inverse at each limiting label,
on the same greatest MHD development that crossed the limiting
slice. These are local germs; gluing them into an extended
periodic pressure chart is a separate step. -/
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
theorem actual_pressure_endpoint_patches {i : Family} {ρ L V κ H R₁ : ℝ}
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
      let c₀ := g.e.ℓ (g.U (PressureEnergy.event B.start B.lo)) -
        PressureRows.label (PressureEnergy.event B.start B.lo)
      ∃ X : Top.Cell B → ℝ,
        (∀ z : Top.Cell B, Tendsto (fun s => g.Φ (PressureEnergy.event s z)) (𝓝[<] b) (𝓝 (X z))) ∧
        ∀ z : Top.Cell B,
          let p := PressureEnergy.event b z +
            (X z-PressureRows.label (PressureEnergy.event b z)) • PressureRows.db
          ∃ φ : Divergence.Scalar, (PressureRows.Chart.mk u.sol φ g.e).Patch c₀ p ∧
            PressureRows.forward u.sol g.e.ℓ c₀ p = PressureEnergy.event b z ∧
            ContDiffAt ℝ ∞ φ (PressureEnergy.event b z) := by
  obtain ⟨W,hW,hPast⟩ := actual_physical_restart_past (ρ := ρ) (L := L) (V := V) (R₁ := R₁)
    hSpec δ hd m
  obtain ⟨A₀,hA₀,hDrift⟩ := short_position_drift (R := R₁) hSpec
  let E := 2*A₀+price i ρ
  have hThin : ∀ᶠ ε : ℝ in 𝓝[>] 0, E*(ε^26+ε^49) ≤ W/4 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hc : ContinuousAt (fun ε : ℝ => E*(ε^26+ε^49)) 0 :=
      continuousAt_const.mul ((continuousAt_id.pow 26).add (continuousAt_id.pow 49))
    exact (hc.eventually_lt continuousAt_const (by simpa using (show 0 < W/4 by positivity))).mono
      fun _ h => h.le
  refine ⟨W,hW,fun L₀ => ?_⟩
  filter_upwards [hPast L₀,Ioc_mem_nhdsGT zero_lt_one,hThin] with ε hPast he hThin
  intro D r R F ζ B₀ m₀ N q p₀ P n₀ n C' τ a x T U d ξ u w t g D₁ b j A B
    h entry hg arr ref hV hq hN hw hpos heq hb hDur hOrder hj hA hPhys hTube hNear hFloor hSup c₀
  obtain ⟨h₁,hh₁,C,hC,hNew⟩ := hPast h entry hg arr ref hV hq hN hw hpos heq
    hb hDur hOrder hj hA hPhys hTube hNear hFloor hSup
  obtain ⟨X,hLimit⟩ := pressure_position_left_limit hSpec he.1 he.2 hb heq hTube
  refine ⟨X,hLimit,?_⟩
  intro z p
  have hStart : B.start ∈ interior (Times ε τ i) := h.time.last i
  have hs₀ : 0 < B.start :=
    (by norm_num : (0:ℝ)<73).trans_le
      ((h.ready.formation.late i).trans (h.time.control (interior_subset hStart)).1.1.le)
  let l := z.1 0
  let y : FullAtlas.Y 2 := fun j => z.1 j.succ
  let Lx := w.Φ (B.start,B.lo 0)-W/4
  let Rx := w.Φ (B.start,B.hi 0)+W/4
  have hLabel : |l| ≤ δ := (box_fits he.1 (τ i) hd).labels z.property
  have hl : |l| < ρ/2 := by linarith only [hLabel,hw,entry.size.1]
  have hδρ : δ ≤ ρ := by linarith only [hw,entry.size.1]
  have hm := (entry.position_strict (interior_subset hStart)).monotoneOn
  have hLo : -δ ∈ Icc (-ρ) ρ := ⟨by linarith only [hδρ],by linarith only [hδρ,hd]⟩
  have hHi : δ ∈ Icc (-ρ) ρ := ⟨by linarith only [hδρ,hd],hδρ⟩
  have hxl : w.Φ (B.start,B.lo 0) ≤ w.Φ (B.start,l) :=
    hm hLo (abs_le.mp (hLabel.trans hδρ)) (abs_le.mp hLabel).1
  have hxr : w.Φ (B.start,l) ≤ w.Φ (B.start,B.hi 0) :=
    hm (abs_le.mp (hLabel.trans hδρ)) hHi (abs_le.mp hLabel).2
  have hBand : ∀ᶠ s in 𝓝[<] b, g.Φ (PressureEnergy.event s z) ∈ Icc Lx Rx := by
    filter_upwards [(show ∀ᶠ s in 𝓝[<] b, s ∈ Ioo B.start b from Ioo_mem_nhdsLT hb)] with s hs
    have len : s-B.start ≤ 2*ε^50 := by linarith only [hs.2,hDur]
    have drift := hDrift he.1 he.2 heq (hTube s hs) len s (right_mem_Icc.mpr hs.1.le)
      ⟨z,z.property⟩
    have entrance := entrance_position_plane h entry hg hStart hl y
    rw [← ClockVariation.space_event B.start z, ← (hpos z z.property).eq_of_nhds] at entrance
    have hP := zero_le_one.trans (price_one i ρ)
    have hdist : |g.Φ (PressureEnergy.event s z)-w.Φ (B.start,l)| ≤ W/4 :=
      (abs_sub_le _ _ _).trans ((add_le_add drift entrance).trans (le_trans (by
        dsimp only [E]
        nlinarith only [mul_nonneg hA₀ (pow_nonneg he.1.le 26),
          mul_nonneg hP (pow_nonneg he.1.le 26),mul_nonneg hP (pow_nonneg he.1.le 49)]) hThin))
    have hr := abs_le.mp hdist
    exact ⟨by dsimp [Lx]; linarith only [hr.1,hxl],by dsimp [Rx]; linarith only [hr.2,hxr]⟩
  have hx : X z ∈ Icc Lx Rx := isClosed_Icc.mem_of_tendsto (hLimit z) hBand
  have hp : p = FullAtlas.event b (X z) y := by
    dsimp only [p]
    rw [ClockVariation.space_event]
    rw [show PressureRows.label (FullAtlas.event b l y) = l from FullAtlas.long_event _ _ _]
    change FullAtlas.event b l y + (X z-l) • Cartesian.e (some 0) = FullAtlas.event b (X z) y
    rw [sub_smul]
    unfold FullAtlas.event
    abel
  have hNew' := hNew b (left_mem_Icc.mpr (le_add_of_nonneg_right hh₁.le)) (X z) hx y
  have eLimit : Tendsto (fun s => g.graph (PressureEnergy.event s z)) (𝓝[<] b) (𝓝 p) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
    have hEvt : Tendsto (fun s => PressureEnergy.event s z) (𝓝[<] b)
        (𝓝 (PressureEnergy.event b z)) :=
      ((Box.event_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hi)
    have hL := PressureRows.label.continuous.continuousAt.tendsto.comp hEvt
    exact hEvt.add (((hLimit z).sub hL).smul tendsto_const_nhds)
  have hpDom : p ∈ u.dom := by rw [hp]; exact hNew'.1
  have hpDiff : ContDiffAt ℝ ∞ u.sol p := by rw [hp]; exact hNew'.2.1
  exact endpoint_pressure_patch arr.greatest hSpec he.1 heq hs₀ hb hj hPhys hTube
    (fun s hs => hFloor s hs s (right_mem_Icc.mpr hs.1.le)) z.property (X z)
    eLimit hpDom hpDiff

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.actual_pressure_endpoint_patches
