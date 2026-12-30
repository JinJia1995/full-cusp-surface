import MHDFourCusp.HighCollarOnPrefix
import MHDFourCusp.PrefixRestartBuffer

/-! On every short physical pressure prefix, a fixed Cartesian
band is present in the original greatest development. The two
fixed-width exterior Cauchy tents fill out the pressure image. -/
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

set_option maxHeartbeats 1600000 in
theorem cauchy_prefix_restart_band {i : Family} {ρ L V κ H R₁ : ℝ}
    (hSpec : Radius i κ H) (δ : ℝ) (hd : 0 < δ) (m : ℕ) :
    ∃ W > (0:ℝ), W ≤ lo i*δ^3/64 ∧ ∃ C ≥ (0:ℝ), ∀ L₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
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
      (∃ Z, Regional.Control ε Z V) → 260 ≤ q → m+9 ≤ N → δ ≤ ρ/4 →
      (∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (PressureEnergy.event B.start z)] (chart u w ρ).Φ) →
      g.e = branch i ε →
      ∀ b, ∀ hb : B.start < b, b ∈ physicalPrefixes (perturbedProblem ε ξ) B g →
      b-B.start ≤ 2*ε^50 → Top.Tube (through B b hb.le) g id rest κ R₁ D₁ (fraction i*ε) →
      ∀ s ∈ Ioc B.start b, ∀ y : FullAtlas.Y 2,
        (∀ j, y j ∈ Icc (B.lo j.succ) (B.hi j.succ)) →
        let l := w.Φ (B.start,B.lo 0)
        let r := w.Φ (B.start,B.hi 0)
        (∀ x ∈ Icc (l-W) (r+W), FullAtlas.event s x y ∈ u.dom ∧
          ((∃ z ∈ Icc B.lo B.hi,
            g.graph (PressureEnergy.event s z) = FullAtlas.event s x y) ∨
          |x-l| ≤ W ∨ |x-r| ≤ W)) ∧
        (∀ x : ℝ, |x-l| ≤ W ∨ |x-r| ≤ W →
          ∀ α : Word, α.length ≤ m →
            ‖jet α (scaledField ε u.sol) (FullAtlas.event s x y)‖ ≤ C) ∧
        (∀ x : ℝ, |x-l| ≤ W ∨ |x-r| ≤ W →
          ContDiffAt ℝ ∞ u.sol (FullAtlas.event s x y)) := by
  obtain ⟨A,hA,hDrift⟩ := short_position_drift (R := R₁) hSpec
  obtain ⟨W₀,hW₀,C,hC,hWide⟩ := cauchy_collar_fixed_width (ρ := ρ) (L := L) (V := V) hSpec δ hd m
  let W := min W₀ (lo i*δ^3/64)
  have hW : 0 < W := lt_min hW₀ (div_pos (mul_pos (lo_pos i) (pow_pos hd 3)) (by norm_num))
  let E := 2*A+price i ρ
  have hThin : ∀ᶠ ε : ℝ in 𝓝[>] 0, E*(ε^26+ε^49) ≤ W := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hF : ContinuousAt (fun ε : ℝ => E*(ε^26+ε^49)) 0 :=
      continuousAt_const.mul ((continuousAt_id.pow 26).add (continuousAt_id.pow 49))
    exact (hF.eventually_lt continuousAt_const (by simpa using hW)).mono fun _ hf => hf.le
  refine ⟨W,hW,min_le_right _ _,C,hC,fun L₀ => ?_⟩
  filter_upwards [hWide L₀,Ioc_mem_nhdsGT zero_lt_one,hThin] with ε hCollar he hThin
  intro D r R F ζ B₀ m₀ N q p₀ P n₀ C' τ a x T U d ξ u w t g D₁ B
    h entry hg arr ref hV hq hm hw hpos heq b hb hPhys dtime tube s hs y hy l r'
  have hStart : B.start ∈ interior (Times ε τ i) := h.time.last i
  have hs₀ : 0 < B.start :=
    (by norm_num : (0:ℝ)<73).trans_le
      ((h.ready.formation.late i).trans (h.time.control (interior_subset hStart)).1.1.le)
  let Z := fun a : ℝ => (Fin.cases a y : PressureEnergy.Space)
  have zIn {a : ℝ} (ha : a ∈ Icc (B.lo 0) (B.hi 0)) : Z a ∈ Icc B.lo B.hi :=
    ⟨fun j => Fin.cases ha.1 (fun k => (hy k).1) j,
     fun j => Fin.cases ha.2 (fun k => (hy k).2) j⟩
  have ev (s a : ℝ) : PressureEnergy.event s (Z a) = FullAtlas.event s a y := by
    rw [ClockVariation.space_event]
    rfl
  have hLabel (a : ℝ) (ha : a ∈ Icc (B.lo 0) (B.hi 0)) : |a| ≤ δ :=
    (box_fits he.1 (τ i) hd).labels (zIn ha)
  have hTube (a : ℝ) (ha : a ∈ Icc (B.lo 0) (B.hi 0)) :
      |g.Φ (FullAtlas.event s a y)-w.Φ (B.start,a)| ≤ W := by
    have hl : |a| < ρ/2 := by linarith only [hLabel a ha,hw,entry.size.1]
    have hD := hDrift he.1 he.2 heq tube dtime s ⟨hs.1.le,hs.2⟩ ⟨Z a,zIn ha⟩
    have hE := entrance_position_plane h entry hg hStart hl y
    rw [← ev B.start a,← (hpos (Z a) (zIn ha)).eq_of_nhds] at hE
    rw [← ev s a]
    refine (abs_sub_le _ (g.Φ (PressureEnergy.event B.start (Z a))) _).trans
      ((add_le_add hD hE).trans (le_trans ?_ hThin))
    have hP := zero_le_one.trans (price_one i ρ)
    dsimp only [E]
    nlinarith only [mul_nonneg hA (pow_nonneg he.1.le 26),
      mul_nonneg hP (pow_nonneg he.1.le 26),mul_nonneg hP (pow_nonneg he.1.le 49)]
  have ht (x : ℝ) : Cartesian.time 2 (FullAtlas.event s x y)-B.start ∈ Ioc 0 (2*ε^50) := by
    rw [FullAtlas.time_event]
    exact ⟨sub_pos.mpr hs.1,(sub_le_sub_right hs.2 _).trans dtime⟩
  have hOuter (a : ℝ) (ha : |a| = δ) (x : ℝ) (hx : |x-w.Φ (B.start,a)| ≤ W) :=
    hCollar h entry hg arr ref hV hq hm hw B.start hStart a
      (by rw [ha]; linarith only [hd]) ha.le (FullAtlas.event s x y) (ht x)
      (by simpa only [FullAtlas.long_event] using hx.trans (show W ≤ W₀ from min_le_left _ _))
  have hL : |B.lo 0| = δ := by
    change |-δ| = δ
    rw [abs_neg,abs_of_pos hd]
  have hR : |B.hi 0| = δ := by
    change |δ| = δ
    exact abs_of_pos hd
  have hleft := hOuter _ hL
  have hright := hOuter _ hR
  refine ⟨fun x hx => ?_,fun x hx α ha => ?_,fun x hx => ?_⟩
  · have hLo := hTube _ (left_mem_Icc.mpr (B.sides 0))
    have hHi := hTube _ (right_mem_Icc.mpr (B.sides 0))
    refine ⟨physical_prefix_fills_buffered_section hPhys arr.greatest (hs₀.trans hs.1)
      ⟨hs.1.le,hs.2⟩ hy hLo hHi
      (fun x hx => (hleft x hx).1) (fun x hx => (hright x hx).1) hx,?_⟩
    exact buffered_section_cases tube.toStrip ⟨hs.1.le,hs.2⟩ hy hLo hHi hx
  · rcases hx with hx|hx
    · exact (hleft x hx).2.2 α ha
    · exact (hright x hx).2.2 α ha
  · rcases hx with hx|hx
    · exact (hleft x hx).2.1
    · exact (hright x hx).2.1

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.cauchy_prefix_restart_band
