import MHDFourCusp.HighCauchyRestartBand
import MHDFourCusp.HighRestartEntranceRoof
import MHDFourCusp.RestartBandRoof
import MHDFourCusp.RestartBandPeriod
import MHDFourCusp.PrefixRestartRange

/-! Put a raised admissible roof inside the actual greatest MHD
development using the fixed exterior buffer. The roof contains
ordinary Cauchy slices approaching the end of a physical prefix,
without requiring an ambient full-space time slice at that time. -/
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
open CollarRoof (longRoof joined)
open scoped ContDiff Topology

set_option maxHeartbeats 2600000 in
theorem cauchy_prefix_raised_roof {i : Family} {ρ L V κ H R₁ : ℝ}
    (hSpec : Radius i κ H) (δ : ℝ) (hd : 0 < δ) {K : ℝ} (hK : 0 < K) :
    ∃ W > (0:ℝ), ∀ L₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r R F ζ B₀ m₀ : ℝ} {N q p₀ P n₀ : ℕ} {C' τ a x : Family → ℝ}
      {T : ℝ → ℝ} {U : PlaneRays.Profile} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
      {g : PressureRows.Chart} {D₁ : ℝ},
      let B := ClockVariation.box ε (τ i) hd
      FourEntrances N q ε D r R ρ L ζ F p₀ P C' T U τ a x d →
      EntranceStrip N q ρ u d w t → PlaneGap ε 1 R ρ L U τ a x i w →
      Arrival N q F p₀ T U u → RegularCost.Reference N ε B₀ m₀ L₀ n₀ T U τ x →
      (∃ Z, Regional.Control ε Z V) → 260 ≤ q → 9 ≤ N → δ ≤ ρ/4 →
      (∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (PressureEnergy.event B.start z)] (chart u w ρ).Φ) →
      g.e = branch i ε →
      ∀ b, ∀ hb : B.start < b, b ∈ physicalPrefixes (perturbedProblem ε ξ) B g →
      b-B.start ≤ 2*ε^50 → Top.Tube (through B b hb.le) g id MHD.rest κ R₁ D₁ (fraction i*ε) →
      Near (through B b hb.le) g ε →
      let Lx := w.Φ (B.start,B.lo 0)
      let Rx := w.Φ (B.start,B.hi 0)
      let R₀ := RegularCost.lowered T (ε^50/2)
      let R' := joined R₀ B.start ((Lx+Rx)/2) ((Rx-Lx)/2+W) (b-B.start)
      (∀ x, 0 < R' x) ∧ (∀ x y, R' x-R' y ≤ |x-y|/2) ∧
      Cauchy.under (longRoof R') ⊆ u.dom ∧
      MapsTo u.sol (Cauchy.under (longRoof R')) (Metric.closedBall MHD.rest K) ∧
      ∀ s ∈ Ico B.start b, ∀ x ∈ Icc (Lx-W/2) (Rx+W/2), s < R' x := by
  obtain ⟨W,hW,hWmax,C,hC,hBand⟩ :=
    cauchy_prefix_restart_band (ρ := ρ) (L := L) (V := V) (R₁ := R₁) hSpec δ hd 0
  have small (f : ℝ → ℝ) {a : ℝ} (hf : ContinuousAt f 0) (ha : f 0 < a) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, f ε < a :=
    eventually_nhdsWithin_of_eventually_nhds (hf.eventually_lt continuousAt_const ha)
  have hfC := small (fun ε => ε*C) (a := K) (continuousAt_id.mul continuousAt_const)
    (by simpa using hK)
  have hfN := small (fun ε => 2*ε^5) (a := K/2) (continuousAt_const.mul (continuousAt_id.pow 5))
    (by simpa using half_pos hK)
  have hfX := small (fun ε => price i ρ*(ε^26/2)) (a := W)
    (continuousAt_const.mul ((continuousAt_id.pow 26).div_const 2)) (by simpa using hW)
  have hfT := small (fun ε => 8*ε^50) (a := W)
    (continuousAt_const.mul (continuousAt_id.pow 50)) (by simpa using hW)
  refine ⟨W,hW,fun L₀ => ?_⟩
  have hfO := small (fun ε => ε/2+L₀*ε) (a := K/2)
    ((continuousAt_id.div_const 2).add (continuousAt_const.mul continuousAt_id))
    (by simpa using half_pos hK)
  filter_upwards [hBand L₀,Ioc_mem_nhdsGT zero_lt_one,hfC,hfN,hfX,hfT,hfO]
    with ε hBand he hCε hNε hXε hTε hOε
  intro D r R F ζ B₀ m₀ N q p₀ P n₀ C' τ a x T U d ξ u w t g D₁ B
    h entry hg arr ref hV hq hN hw hpos heq b hb hPhys hdur tube hNear Lx Rx R₀ R'
  have hB : B.start ∈ interior (Times ε τ i) := h.time.last i
  have ht₀ : 0 < B.start :=
    (by norm_num : (0:ℝ)<73).trans_le
      ((h.ready.formation.late i).trans (h.time.control (interior_subset hB)).1.1.le)
  have hOldSmall : ε^q/2+L₀*ε ≤ K/2 := by
    have hh : ε^q ≤ ε := by
      simpa only [pow_one] using pow_le_pow_of_le_one he.1.le he.2 (show 1 ≤ q by omega)
    linarith only [hh,hOε]
  obtain ⟨hR,hSlope,hOld,hOldBall⟩ :=
    CollarRoof.actual_roof_data arr ref he.1 (by omega) hOldSmall
  have hRoof : ∀ x ∈ Icc (Lx-W) (Rx+W), B.start < R₀ x :=
    old_roof_over_full_entrance h entry hg hd hw (interior_subset hB) hWmax
  have hρ := entry.size.1
  have hδρ : δ ≤ ρ := by linarith only [hw,hρ]
  have hm := (entry.position_strict (interior_subset hB)).monotoneOn
  have hLo : -δ ∈ Icc (-ρ) ρ := ⟨by linarith only [hδρ],by linarith only [hδρ,hd]⟩
  have hHi : δ ∈ Icc (-ρ) ρ := ⟨by linarith only [hδρ,hd],hδρ⟩
  have hLR : Lx ≤ Rx := hm hLo hHi (neg_le_self hd.le)
  have hBase (z : PressureEnergy.Space) (hz : z ∈ Icc B.lo B.hi) :
      u.sol (g.graph (PressureEnergy.event B.start z)) ∈ Metric.closedBall MHD.rest (K/2) := by
    have hl := (box_fits he.1 (τ i) hd).labels hz
    have hl' : |z 0| < ρ/2 := by linarith only [hl,hw,hρ]
    have hp := entrance_position_plane h entry hg hB hl' (fun j => z j.succ)
    rw [← ClockVariation.space_event,← (hpos z hz).eq_of_nhds] at hp
    have hp' := abs_le.mp (hp.trans hXε.le)
    have hzρ := abs_le.mp (hl.trans hδρ)
    have hxl : Lx ≤ w.Φ (B.start,z 0) := hm hLo hzρ (abs_le.mp hl).1
    have hxr : w.Φ (B.start,z 0) ≤ Rx := hm hzρ hHi (abs_le.mp hl).2
    have hposRoof : B.start < R₀ (g.Φ (PressureEnergy.event B.start z)) :=
      hRoof _ ⟨by linarith only [hxl,hp'.1],by linarith only [hxr,hp'.2]⟩
    apply hOldBall
    have htime : Cartesian.time 2 (g.graph (PressureEnergy.event B.start z)) = B.start := by
      rw [PressureRows.Chart.graph,map_add,map_smul,show Cartesian.time 2 PressureRows.db = 0 from by
        simp [PressureRows.db,Divergence.dx,Cartesian.time,Cartesian.e],smul_zero,add_zero,
        ClockVariation.space_event,FullAtlas.time_event]
    exact ⟨by rw [htime]; exact ht₀.le,by
      change Cartesian.time 2 (g.graph (PressureEnergy.event B.start z)) <
        R₀ (PressureRows.label (g.graph (PressureEnergy.event B.start z)))
      rwa [htime,g.graph_label]⟩
  have hBand' := hBand h entry hg arr ref hV hq (by omega) hw hpos heq b hb hPhys hdur tube
  have hc (s : ℝ) (hs : s ∈ Ioo B.start b) (x : ℝ) (hx : x ∈ Icc (Lx-W) (Rx+W)) :
      ∀ y : FullAtlas.Y 2, FullAtlas.event s x y ∈ u.dom ∧
        u.sol (FullAtlas.event s x y) ∈ Metric.closedBall MHD.rest K := by
    apply CollarRoof.Development.band_periodic u (by positivity : 0 < 2*Real.pi) (fun _ => rfl)
    intro y hy
    obtain ⟨inside,outer,_⟩ := hBand' s ⟨hs.1,hs.2.le⟩ y hy
    obtain ⟨hi,hp⟩ := inside x hx
    refine ⟨hi,?_⟩
    rcases hp with ⟨z,hz,heq'⟩|hp
    · have hh := physical_prefix_ball hPhys arr.greatest ht₀ hNear hBase
        ⟨hs.1.le,hs.2.le⟩ hz
      rw [heq'] at hh
      exact Metric.closedBall_subset_closedBall (by linarith only [hNε]) hh
    · have hh := outer x hp [] (by decide)
      change ‖ε⁻¹ • (u.sol (FullAtlas.event s x y)-MHD.rest)‖ ≤ C at hh
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he.1),inv_mul_eq_div] at hh
      have hv := (div_le_iff₀ he.1).mp hh
      apply Metric.mem_closedBall.mpr
      rw [dist_eq_norm]
      exact hv.trans (by linarith only [hCε])
  let c := (Lx+Rx)/2
  let r := (Rx-Lx)/2+W
  have hr : 0 < r := by dsimp [r]; linarith only [hLR,hW]
  have hInside (x : ℝ) (hx : |x-c| ≤ r) : x ∈ Icc (Lx-W) (Rx+W) := by
    have hh := abs_le.mp hx
    dsimp [c,r] at hh
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  obtain ⟨hP,hS,hD,hCore⟩ := CollarRoof.known_band_raises_roof
    (H := b-B.start) (c := c) (r := r) (K := Metric.closedBall MHD.rest K)
    u hR hSlope hr (fun x hx => hRoof x (hInside x hx)) (fun p hp =>
      ⟨hOld hp,Metric.closedBall_subset_closedBall (by linarith only [hK]) (hOldBall hp)⟩)
    (fun p hp hp' hx => by
      have hh := hc (Cartesian.time 2 p) ⟨hp,by linarith only [hp']⟩
        (Cartesian.longitudinal 2 p) (hInside _ hx.le) (FullAtlas.transverse p)
      rwa [FullAtlas.event_coordinates] at hh)
  refine ⟨hP,hS,fun p hp => (hD p hp).1,fun p hp => (hD p hp).2,?_⟩
  intro s hs x hx
  apply hCore s (by linarith only [hs.2]) x
  have htime : s-B.start ≤ 2*ε^50 := (sub_le_sub_right hs.2.le _).trans hdur
  have hh : |x-c| < r-2*(s-B.start) := by
    apply abs_lt.mpr
    dsimp [r,c]
    exact ⟨by linarith only [hx.1,htime,hTε],by linarith only [hx.2,htime,hTε]⟩
  linarith only [hh]

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.cauchy_prefix_raised_roof
