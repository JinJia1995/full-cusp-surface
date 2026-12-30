import MHDFourCusp.IncomingMagneticRoof
import MHDFourCusp.PositivePrefixBufferedSlice

/-! A fixed buffered slice for every time of a positive-spacing
prefix. The center uses only the eight low pressure words; the
exterior pieces use the original Cauchy datum. -/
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

/-- The physical divergence vanishes throughout the regular open incoming strip. -/
def IncomingMagnetic {ξ : PressureEnergy.Space → State} {ε : ℝ}
    (u : Development (perturbedProblem ε ξ)) (B : Box) (g : PressureRows.Chart)
    (b : ℝ) : Prop :=
  ∀ s ∈ Ioo B.start b, ∀ z ∈ Icc B.lo B.hi,
    Divergence.divB u.sol (g.graph (PressureEnergy.event s z)) = 0

set_option maxHeartbeats 2700000 in
theorem positive_prefix_buffered_slice_with_magnetic {i : Family}
    {ρ L V Breg κ H M K G J O A Wₜ X A₀ M₀ : ℝ} {n n₀ : ℕ}
    (hSpec : Radius i κ H) (δ : ℝ) (hd : 0 < δ) (hn : 16 ≤ n) :
    ∃ W > (0:ℝ), ∃ η > (0:ℝ), (∃ K > η, MHD.CartesianEnergy.Ball K) ∧ ∀ L₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r R F ζ B₀ m₀ : ℝ} {N q p₀ P nRef : ℕ} {C' τ a x : Family → ℝ}
      {T : ℝ → ℝ} {U : PlaneRays.Profile} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
      {g : PressureRows.Chart} {b j I Z : ℝ},
      let B := ClockVariation.box ε (τ i) hd
      FourEntrances N q ε D r R ρ L ζ F p₀ P C' T U τ a x d →
      EntranceStrip N q ρ u d w t → PlaneGap ε 1 R ρ L U τ a x i w →
      Arrival N q F p₀ T U u → RegularCost.Reference N ε B₀ m₀ L₀ nRef T U τ x →
      (∃ Z, Regional.Control ε Z Breg) → 260 ≤ q → 17 ≤ N → δ ≤ ρ/4 →
      (∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (PressureEnergy.event B.start z)] (chart u w ρ).Φ) →
      g.e = branch i ε →

      B.start < b → 0 < j →
      HighCell n q ρ δ L κ M K H V G I Z J O n₀ A Wₜ X B u w →
      ReserveSmall i ε ρ L κ M J →
      MatchesFace B (chart u w ρ) B g →
      ReadyFace i B (chart u w ρ) δ ε K →
      SliceTest (perturbedProblem ε ξ) B g i ε A₀ M₀ n →
      (∀ s ∈ Ioo B.start b, s ∈ physicalPrefixes (perturbedProblem ε ξ) B g ∧
        j ≤ Top.μ B g s) →
      let Lx := w.Φ (B.start,B.lo 0)-W/2
      let Rx := w.Φ (B.start,B.hi 0)+W/2
      BufferedSlice u B g b Lx Rx η ∧
      (∀ s ∈ Ioo B.start b, ∀ z ∈ Icc B.lo B.hi,
        Lx+W/4+(ε^26+ε^49) ≤ g.Φ (PressureEnergy.event s z) ∧
        g.Φ (PressureEnergy.event s z)+(ε^26+ε^49) ≤ Rx-W/4) ∧
      ContinuedBufferedBand u b (Lx+W/4) (Rx-W/4) ∧
      BufferedEndpoint u B g b (Lx+W/4) (Rx-W/4) (ε^26+ε^49) κ ∧
      ((∀ z, Divergence.datumDiv ξ z = 0) → IncomingMagnetic u B g b) := by

  obtain ⟨Kball,hBall,hSpeed⟩ := CollarRoof.common_exterior_ball
  let η := Kball/8
  have hη : 0 < η := div_pos hBall.pos (by norm_num)
  have hηa : 4*η ≤ Kball := by dsimp [η]; linarith only [hBall.pos]
  have h4η : 0 < 4*η := by positivity
  have hΩ : Metric.ball MHD.rest (4*η) ⊆ MHD.Ω := fun p hp =>
    (hBall.safe p (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hp).le.trans hηa))).1
  let R₁ := stateBound i ρ L κ M+1
  obtain ⟨W₀,hW₀,hW0max,C₀,hC₀,hBand⟩ :=
    cauchy_prefix_restart_band (ρ := ρ) (L := L) (V := Breg) (R₁ := R₁) hSpec δ hd 8
  obtain ⟨W₁,hW₁,hRoof⟩ := cauchy_prefix_raised_roof (ρ := ρ) (L := L) (V := Breg)
    (R₁ := R₁) hSpec δ hd hη
  obtain ⟨Y,hY,hMatch⟩ := matching_prefixes i δ hd K A₀ M₀
  obtain ⟨E,hE,hDrift⟩ := short_position_drift (R := R₁) hSpec
  let W := min W₀ W₁
  have hW : 0 < W := lt_min hW₀ hW₁
  have hW0 : W ≤ W₀ := min_le_left _ _
  have hW1 : W ≤ W₁ := min_le_right _ _
  let D := 2*E+price i ρ
  have hThin : ∀ᶠ ε : ℝ in 𝓝[>] 0, (D+1)*(ε^26+ε^49) ≤ W/8 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hf : ContinuousAt (fun ε : ℝ => (D+1)*(ε^26+ε^49)) 0 :=
      continuousAt_const.mul ((continuousAt_id.pow 26).add (continuousAt_id.pow 49))
    exact (hf.eventually_lt continuousAt_const (by simpa using div_pos hW (show (0:ℝ)<8 by norm_num))).mono fun _ h => h.le
  refine ⟨W,hW,η,hη,⟨Kball,by dsimp [η]; linarith only [hBall.pos],hBall⟩,fun L₀ => ?_⟩
  have hMagWidth : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4*ε^50 < W/4 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact ((continuousAt_const.mul (continuousAt_id.pow 50)).eventually_lt
      continuousAt_const (by simpa using div_pos hW (show (0:ℝ) < 4 by norm_num)))
  have hRoofSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε/2+L₀*ε < Kball := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (((continuousAt_id.div_const 2).add (continuousAt_const.mul continuousAt_id)).eventually_lt
      continuousAt_const (by simpa using hBall.pos))
  filter_upwards [hBand L₀,hRoof L₀,hMatch,trace_radius_small i Y,hThin,hMagWidth,hRoofSmall,
    Ioc_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num), Ioc_mem_nhdsGT hη] with ε hBand hRoof hMatch hTrace hThin hMagWidth hRoofSmall he heη
  intro D' r R F ζ B₀ m₀ N q p₀ P nRef C' τ a x T U d ξ u w t g b j I Z B
    h entry hg arr ref hV hq hN hw hpos heq hb hj cell hReserve hFace hReady hSlice hPast Lx Rx
  let dε := ε^26+ε^49
  have hs₀ : 0 < B.start :=
    (by norm_num : (0:ℝ)<73).trans_le
      ((h.ready.formation.late i).trans
        (h.time.control (interior_subset (h.time.last i))).1.1.le)
  have hPhys (s) (hs : s ∈ Ioo B.start b) : s ∈ physicalPrefixes (perturbedProblem ε ξ) B g :=
    (hPast s hs).1
  have hmFace (s) (hs : s ∈ Ioo B.start b) :
      MatchesFace B (chart u w ρ) (through B s hs.1.le) g :=
    ⟨hFace.time,hFace.cell,hFace.state_germ⟩
  have hResult (s) (hs : s ∈ Ioo B.start b) :
      s-B.start < (51/49)*ε^50 ∧ Result i (through B s hs.1.le) g id ε Y := by
    obtain ⟨_,hStrip,_⟩ := hPhys s hs
    exact hMatch hReady (hmFace s hs) hn hStrip (fun v hv hd hT =>
      hSlice.prefix hv.1 (physical_previous (hPhys s hs) hv) hd hT)
  have hNear (s) (hs : s ∈ Ioo B.start b) : Near (through B s hs.1.le) g ε := by
    have dur : s-B.start ≤ 2*ε^50 :=
      (hResult s hs).1.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg he.1.le 50))
    intro v hv z α hα
    exact (trace_drift (hResult s hs).2.trace hv (left_mem_Icc.mpr hv.1)
      ((sub_le_sub_right hv.2 _).trans dur) z α hα).trans
      (hTrace.trans (by linarith only [pow_nonneg he.1.le 5]))
  have hTube (s) (hs : s ∈ Ioo B.start b) :
      Top.Tube (through B s hs.1.le) g id MHD.rest κ R₁ (A+1) (fraction i*ε) := by
    obtain ⟨_,_,_,tube⟩ := (hResult s hs).2.tube
    exact cell.near_tube (hmFace s hs) (hNear s hs) he.2 (by omega) hReserve tube
  have hDur (s) (hs : s ∈ Ioo B.start b) : s-B.start ≤ 2*ε^50 :=
    (hResult s hs).1.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg he.1.le 50))
  have hBand' := hBand (D₁ := A+1) h entry hg arr ref hV hq hN hw hpos heq
  have hRoof' := hRoof (D₁ := A+1) h entry hg arr ref hV hq (by omega) hw hpos heq
  obtain ⟨region,_,_⟩ := hSpec.region he.1 R₁
  have reg : ∀ w ∈ rangeSet κ R₁, (symbols g.e).RegularAt w := by
    rw [heq]
    exact fun w hw => region.smooth w (region.inside hw)
  let S := {p : ℝ × PressureEnergy.Space // p.1 ∈ Ioo B.start b ∧ p.2 ∈ Icc B.lo B.hi}
  let z : S → Point := fun p => PressureEnergy.event p.1.1 p.1.2
  let K₀ := rangeSet κ R₁ ∩ {w : Q | j ≤ w.2.1.1}
  have hK₀ : IsCompact K₀ :=
    region.compact.inter_right (isClosed_le continuous_const continuous_snd.fst.fst)
  have hSmooth (p : S) : Smooth g (z p) :=
    (hTube p.1.1 p.2.1).smooth _ (right_mem_Icc.mpr p.2.1.1.le) _ p.2.2
  have hIn (p : S) : state g (z p) ∈ K₀ := by
    have tube := hTube p.1.1 p.2.1
    have ht : p.1.1 ∈ Icc B.start p.1.1 := right_mem_Icc.mpr p.2.1.1.le
    refine ⟨in_range (tube.close _ ht _ p.2.2) (tube.bounded _ ht _ p.2.2),?_⟩
    exact (hPast _ p.2.1).2.trans (tube.toStrip.lower ht p.2.2)
  have hWords : Ordinary.SmoothJetBound z 8 (fun _ => state g) := by
    refine ⟨fun p => (hSmooth p).packed,fun α hα => ⟨max 0 (A+1),le_max_left _ _,?_⟩⟩
    intro p
    exact (cell.near_word (hmFace p.1.1 p.2.1) (hNear p.1.1 p.2.1) he.2 α (by omega)
      (by omega) _ (right_mem_Icc.mpr p.2.1.1.le) _ p.2.2).trans (le_max_right _ _)
  obtain ⟨C,hC,hJet⟩ := Ordinary.cartesian_from_pressure hK₀ hIn
    (fun w hw => ⟨reg w hw.1,hj.trans_le hw.2⟩) hSmooth hWords
  let C₁ := max C₀ (max η C / ε)
  have hPeriod (k : Fin 2) : (perturbedProblem ε ξ).period k = 2*Real.pi := rfl
  have hSpare : ∀ s ∈ Ioo B.start b, ∀ z ∈ Icc B.lo B.hi,
      Lx+W/4+dε ≤ g.Φ (PressureEnergy.event s z) ∧
      g.Φ (PressureEnergy.event s z)+dε ≤ Rx-W/4 := by
      intro s hs z hz
      let l := z 0
      let y : FullAtlas.Y 2 := fun j => z j.succ
      have hLabel := (box_fits he.1 (τ i) hd).labels hz
      have hp := entry.size.1
      have hl : |l| < ρ/2 := by change |z 0| < _; linarith only [hLabel,hw,hp]
      -- The entrance estimate uses the interior of the late time interval.
      have hEntry := entrance_position_plane h entry hg (h.time.last i) hl y
      change |(chart u w ρ).Φ (FullAtlas.event B.start (z 0) (fun k => z k.succ)) -
        w.Φ (B.start,l)| ≤ price i ρ*(ε^26/2) at hEntry
      rw [← ClockVariation.space_event B.start z,← (hpos z hz).eq_of_nhds] at hEntry
      have hD := hDrift he.1 (he.2.trans (by norm_num)) heq (hTube s hs) (hDur s hs) s
        (right_mem_Icc.mpr hs.1.le) ⟨z,hz⟩
      have hP := zero_le_one.trans (price_one i ρ)
      have habs : |g.Φ (PressureEnergy.event s z)-w.Φ (B.start,l)| ≤ D*dε :=
        (abs_sub_le _ _ _).trans ((add_le_add hD hEntry).trans (by
          dsimp only [D,dε]
          nlinarith only [mul_nonneg hE (pow_nonneg he.1.le 26),
            mul_nonneg hP (pow_nonneg he.1.le 26),mul_nonneg hP (pow_nonneg he.1.le 49)]))
      have hδρ : δ ≤ ρ := by linarith only [hw,hp]
      have hm := (entry.position_strict (interior_subset (h.time.last i))).monotoneOn
      have hLo : -δ ∈ Icc (-ρ) ρ := ⟨by linarith only [hδρ],by linarith only [hδρ,hd]⟩
      have hHi : δ ∈ Icc (-ρ) ρ := ⟨by linarith only [hδρ,hd],hδρ⟩
      have hxl : w.Φ (B.start,B.lo 0) ≤ w.Φ (B.start,l) :=
        hm hLo (abs_le.mp (hLabel.trans hδρ)) (abs_le.mp hLabel).1
      have hxr : w.Φ (B.start,l) ≤ w.Φ (B.start,B.hi 0) :=
        hm (abs_le.mp (hLabel.trans hδρ)) hHi (abs_le.mp hLabel).2
      have hde : D*dε+dε ≤ W/4 := by
        change (D+1)*(ε^26+ε^49) ≤ W/8 at hThin
        dsimp only [dε]
        linarith only [hThin,hW]
      have hposL := (abs_le.mp habs).1
      have hposR := (abs_le.mp habs).2
      change D*dε+dε ≤ W/4 at hde
      generalize D*dε = budget at hposL hposR hde
      change w.Φ (B.start,B.lo 0)-W/2+W/4+dε ≤ g.Φ (PressureEnergy.event s z) ∧
        g.Φ (PressureEnergy.event s z)+dε ≤ w.Φ (B.start,B.hi 0)+W/2-W/4
      exact ⟨by linarith only [hxl,hposL,hde],by linarith only [hxr,hposR,hde]⟩
  have buffered : BufferedSlice u B g b Lx Rx η := by
    unfold BufferedSlice
    constructor
    · intro s hs z hz
      have hs' := hSpare s hs z hz
      exact ⟨(show Lx+dε ≤ Lx+W/4+dε by linarith).trans hs'.1,
        hs'.2.trans (sub_le_self _ (by positivity))⟩
    · refine ⟨C₁,hC₀.trans (le_max_left _ _),?_⟩
      intro s hs x hx
      let b' := (s+b)/2
      have hb' : b' ∈ Ioo B.start b := by dsimp [b']; exact
        ⟨by linarith only [hs.1,hs.2],by linarith only [hs.2]⟩
      have hs' : s < b' := by dsimp [b']; linarith only [hs.2]
      obtain ⟨_,_,hDom,hVal,hCore⟩ :=
        hRoof' b' hb'.1 (hPhys b' hb') (hDur b' hb') (hTube b' hb') (hNear b' hb')
      let F := fun p : Cartesian.Space 2 =>
        0 < Cartesian.time 2 p ∧ p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall MHD.rest η ∧
        ContDiffAt ℝ ∞ u.sol p ∧ ∀ α : Word, α.length ≤ 8 → ‖jet α (scaledField ε u.sol) p‖ ≤ C₁
      have hfull : ∀ y : FullAtlas.Y 2, F (FullAtlas.event s x y) := by
        apply CollarRoof.all_transverse_of_periodic (F := F) (show 0 < 2*Real.pi by positivity)
        · intro k
          exact CollarRoof.Development.smooth_data_periodic u ε C₁ 8 k
        · intro y hy
          let p := FullAtlas.event s x y
          have htime : 0 < Cartesian.time 2 p := by
            simpa only [p,FullAtlas.time_event] using hs₀.trans hs.1
          have hVal' : u.sol p ∈ Metric.closedBall MHD.rest η := by
            let l := w.Φ (B.start,B.lo 0)
            let r := w.Φ (B.start,B.hi 0)
            let Q' := CollarRoof.joined (RegularCost.lowered T (ε^50/2)) B.start
              ((l+r)/2) ((r-l)/2+W₁) (b'-B.start)
            have hm : p ∈ Cauchy.under (CollarRoof.longRoof Q') := by
              refine ⟨htime.le,?_⟩
              change Cartesian.time 2 p < Q' (Cartesian.longitudinal 2 p)
              simpa only [p,FullAtlas.time_event,FullAtlas.long_event] using hCore s ⟨hs.1.le,hs'⟩ x
                ⟨by dsimp only [Lx] at hx; linarith only [hx.1,hW1],
                 by dsimp only [Rx] at hx; linarith only [hx.2,hW1]⟩
            exact hVal hm
          obtain ⟨inside,outside,hsmooth⟩ :=
            hBand' s hs.1 (hPhys s hs) (hDur s hs) (hTube s hs) s ⟨hs.1,le_rfl⟩ y hy
          obtain ⟨hin,hcases⟩ := inside x
            ⟨by dsimp only [Lx] at hx; linarith only [hx.1,hW0,hW],
             by dsimp only [Rx] at hx; linarith only [hx.2,hW0,hW]⟩
          refine ⟨htime,hin,hVal',?_⟩
          rcases hcases with ⟨z',hz',hh⟩|hh
          · have hreg := physical_prefix_representation (hPhys s hs) arr.greatest (hs₀.trans hs.1)
              (right_mem_Icc.mpr hs.1.le) hz'
            rw [hh] at hreg
            refine ⟨hreg.2.2,fun α hα => ?_⟩
            have hraw := hJet α hα ⟨(s,z'),hs,hz'⟩
            have hv : ‖jet α u.sol p‖ ≤ C := by
              have hEq := (jet_congr hreg.2.1 α).self_of_nhds
              change ‖jet α g.u (g.graph (PressureEnergy.event s z'))‖ ≤ C at hraw
              rwa [hh,hEq] at hraw
            exact (scaled_word_bound he.1 hreg.2.2 hVal' hv).trans (le_max_right _ _)
          · exact ⟨hsmooth x hh,fun α hα => (outside x hh α hα).trans (le_max_left _ _)⟩
      intro y
      exact (hfull y).2
  obtain ⟨buffer,C,hC,hData⟩ := buffered
  let r := W/16
  have hr : 0 < r := by dsimp [r]; positivity
  have hAcross : ContinuedBufferedBand u b (Lx+W/4) (Rx-W/4) := by
    refine physical_band_past_limit (r := r) he.1
      (he.2.trans (by norm_num)) h4η (by linarith only [heη.2]) hηa hBall hΩ hr hC hs₀.le hb 2
      u arr.greatest (hSpeed ε ξ) ?_ ?_
    · intro s hs c hc
      let b' := (s+b)/2
      have hb' : b' ∈ Ioo B.start b := by dsimp [b']; exact
        ⟨by linarith only [hs.1,hs.2],by linarith only [hs.2]⟩
      have hs' : s < b' := by dsimp [b']; linarith only [hs.2]
      obtain ⟨hP,hS,hDom,hVal,hCore⟩ :=
        hRoof' b' hb'.1 (hPhys b' hb') (hDur b' hb') (hTube b' hb') (hNear b' hb')
      refine ⟨_,hP,hS,?_,hDom, hVal.mono_right (Metric.closedBall_subset_closedBall
        (by linarith only [hη,hηa]))⟩
      intro x hx
      have hxc := abs_le.mp hx
      dsimp only [r] at hxc
      dsimp only [Lx,Rx] at hc
      exact hCore s ⟨hs.1.le,hs'⟩ x
        ⟨by linarith only [hc.1,hxc.1,hW1,hW],by linarith only [hc.2,hxc.2,hW1,hW]⟩
    · intro s hs c hc z hz p
      have hxc := abs_le.mp hz
      change Lx+W/4 ≤ c ∧ c ≤ Rx-W/4 at hc
      obtain ⟨hcl,hcr⟩ := hc
      have hxL : -(W/4) ≤ z 0 := (show -(W/4) ≤ -(2*r) by dsimp [r]; linarith).trans hxc.1
      have hxR : z 0 ≤ W/4 := hxc.2.trans (show 2*r ≤ W/4 by dsimp [r]; linarith)
      have hl := add_le_add hcl hxL
      have hrr := add_le_add hcr hxR
      have hx : c+z 0 ∈ Icc Lx Rx :=
        ⟨(show Lx = Lx+W/4+ -(W/4) by ring).le.trans hl,
         hrr.trans_eq (show Rx-W/4+W/4 = Rx by ring)⟩
      have hh := hData s hs (c+z 0) hx (fun j => z j.succ)
      have hEvent : p = FullAtlas.event s (c+z 0) (fun j => z j.succ) :=
        Cusp.LocalConstruction.centerJoin_event s c z
      rw [hEvent]
      exact ⟨hh.1,by convert hh.2.1 using 2 <;> ring,hh.2.2.1,hh.2.2.2⟩

  have magnetic : (∀ z, Divergence.datumDiv ξ z = 0) → IncomingMagnetic u B g b := by
    intro hξ s hs z hz
    let b' := (s+b)/2
    have hb' : b' ∈ Ioo B.start b := by
      dsimp [b']
      exact ⟨by linarith only [hs.1,hs.2],by linarith only [hs.2]⟩
    have hs' : s < b' := by dsimp [b']; linarith only [hs.2]
    let R₀ := RegularCost.lowered T (ε^50/2)
    have hSmall : ε^q/2+L₀*ε ≤ Kball := by
      have hq' : ε^q ≤ ε := by
        simpa only [pow_one] using pow_le_pow_of_le_one he.1.le
          (he.2.trans (by norm_num : (1:ℝ)/2 ≤ 1)) (show 1 ≤ q by omega)
      linarith only [hq',hRoofSmall,hBall.pos]
    obtain ⟨hP,hSlope,hOld,hOldBall⟩ :=
      CollarRoof.actual_roof_data arr ref he.1 (by omega) hSmall
    have hWide := old_roof_over_full_entrance h entry hg hd hw
      (interior_subset (h.time.last i)) hW0max
    have hEntrance (x) (hx : x ∈ Icc Lx Rx) : B.start < R₀ x := by
      apply hWide x
      change w.Φ (B.start,B.lo 0)-W₀ ≤ x ∧ x ≤ w.Φ (B.start,B.hi 0)+W₀
      dsimp only [Lx,Rx] at hx
      exact ⟨by linarith only [hx.1,hW,hW0],by linarith only [hx.2,hW,hW0]⟩
    have hSp := hSpare s hs z hz
    let x := g.Φ (PressureEnergy.event s z)
    have hTime : 2*(s-B.start) < W/4 := by
      linarith only [hDur s hs,hMagWidth]
    have hde₀ : 0 ≤ dε := add_nonneg (pow_nonneg he.1.le 26) (pow_nonneg he.1.le 49)
    have hLo : Lx+2*(s-B.start) < x := by
      calc
        Lx + 2*(s-B.start) < Lx + W/4 := add_lt_add_left hTime Lx
        _ ≤ Lx + W/4 + dε := le_add_of_nonneg_right hde₀
        _ ≤ x := hSp.1
    have hHi : x+2*(s-B.start) < Rx := by
      calc
        x + 2*(s-B.start) < x + W/4 := add_lt_add_left hTime x
        _ ≤ (x + dε) + W/4 :=
          add_le_add_right (le_add_of_nonneg_right hde₀) (W/4)
        _ ≤ (Rx - W/4) + W/4 := add_le_add_right hSp.2 (W/4)
        _ = Rx := by ring
    have hLR : Lx < Rx := by linarith only [hLo,hHi,hs.1]
    have hReg : ∀ p ∈ Cauchy.under (CollarRoof.longRoof R₀),
        0 < Cartesian.time 2 p → ContDiffAt ℝ 2 u.sol p :=
      fun p hp ht => contDiffAt_infty.mp (arr.regular p hp ht) 2
    have hBandLocal (t) (ht : t ∈ Ioo B.start b') (v) (hv : v ∈ Icc Lx Rx)
        (y : FullAtlas.Y 2) :
        let p := FullAtlas.event t v y
        p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall MHD.rest Kball ∧ ContDiffAt ℝ 2 u.sol p := by
      obtain ⟨hU,hV,hS,_⟩ := hData t ⟨ht.1,ht.2.trans hb'.2⟩ v hv y
      exact ⟨hU, Metric.closedBall_subset_closedBall (by dsimp [η]; linarith only [hBall.pos]) hV,
        contDiffAt_infty.mp hS 2⟩
    have hDiv := CollarRoof.magnetic_in_buffered_tent hP hSlope hLR hEntrance u hBall
      (fun p hp => ⟨hOld hp,hOldBall hp⟩) hReg hBandLocal hξ
      (fun j => z j.succ) ⟨hs.1,hs'⟩ (hs₀.trans hs.1) hLo hHi
    rw [← graph_coordinates g (PressureEnergy.event s z)]
    simpa only [ClockVariation.space_event,FullAtlas.time_event,FullAtlas.transverse_event,x] using hDiv

  refine ⟨⟨buffer,C,hC,hData⟩,hSpare,hAcross,?_,magnetic⟩
  obtain ⟨X,hX,hLimit⟩ := pressure_position_uniform_left_limit hSpec he.1
    (he.2.trans (by norm_num)) hb heq hTube
  refine ⟨X,hX,hLimit,?_⟩
  intro z p
  have hz : ∀ᶠ s in 𝓝[<] b, g.Φ (PressureEnergy.event s z) ∈
      Icc (Lx+W/4+dε) (Rx-W/4-dε) := by
    filter_upwards [(show ∀ᶠ s in 𝓝[<] b, s ∈ Ioo B.start b from Ioo_mem_nhdsLT hb)] with s hs
    obtain ⟨hl,hr⟩ := hSpare s hs z z.property
    exact ⟨hl,le_sub_iff_add_le.mpr hr⟩
  have hBound := isClosed_Icc.mem_of_tendsto (hLimit.tendsto_at z) hz
  refine ⟨hBound,?_⟩
  let y : FullAtlas.Y 2 := fun k => z.1 k.succ
  have hp : p = FullAtlas.event b (X z) y := by
    dsimp only [p,PressureRows.Chart.atLong]
    rw [ClockVariation.space_event,
      show PressureRows.label (FullAtlas.event b (z.1 0) y) = z.1 0 from FullAtlas.long_event _ _ _]
    change FullAtlas.event b (z.1 0) y+(X z-z.1 0) • Cartesian.e (some 0) =
      FullAtlas.event b (X z) y
    rw [sub_smul]
    unfold FullAtlas.event
    abel
  have hdε : 0 ≤ dε := add_nonneg (pow_nonneg he.1.le _) (pow_nonneg he.1.le _)
  have hx := Icc_subset_Icc (le_add_of_nonneg_right hdε) (sub_le_self _ hdε) hBound
  obtain ⟨hnew,hhnew,_,_,hBandPast⟩ := hAcross
  have hNew := hBandPast b (left_mem_Icc.mpr (le_add_of_nonneg_right hhnew.le)) (X z) hx y
  have hGraph : Tendsto (fun s => g.graph (PressureEnergy.event s z)) (𝓝[<] b) (𝓝 p) := by
    have hId : Tendsto (fun s : ℝ => s) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
    have hEvt : Tendsto (fun s => PressureEnergy.event s z) (𝓝[<] b) (𝓝 (PressureEnergy.event b z)) :=
      ((Box.event_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hId)
    have hL := PressureRows.label.continuous.continuousAt.tendsto.comp hEvt
    exact hEvt.add (((hLimit.tendsto_at z).sub hL).smul tendsto_const_nhds)
  exact endpoint_pressure_patch_with_input arr.greatest hSpec he.1 heq hs₀ hb hj hPhys hTube
    (fun s hs => by
      have hF := (hPast s hs).2
      exact hF) z.property (X z) hGraph (show p ∈ u.dom by rw [hp]; exact hNew.1)
    (show ContDiffAt ℝ ∞ u.sol p by rw [hp]; exact hNew.2.1)

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.positive_prefix_buffered_slice_with_magnetic

