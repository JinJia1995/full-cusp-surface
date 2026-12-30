import MHDFourCusp.RestartPastLimit
import MHDFourCusp.PrefixRestartPhysical
import MHDFourCusp.PrefixRestartRange
import MHDFourCusp.RestartBandPeriod
import MHDFourCusp.HighAffinePhysical

/-! Assemble the fixed-width buffers and the weighted pressure
estimates into a physical continuation past the limiting slice.
The remaining task after this is to construct and glue the pressure
inverse on that new piece. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Set Filter Topology MHD MHD.PressureWord
open Cusp.LocalConstruction (centerJoin centerJoin_event)
open MHD.CartesianEnergy (perturbedProblem Ball)
open FullBoundary (Development Greatest SpeedBound)
open CollarRoof (longRoof)
open PressureEnergy (Box event)
open TerminalTrace (through)
open scoped ContDiff Topology

theorem scaled_word_bound {f : Divergence.Field} {p : Point} {ε K C : ℝ}
    (he : 0 < ε) (h : ContDiffAt ℝ ∞ f p)
    (hK : f p ∈ Metric.closedBall MHD.rest K)
    {α : Word} (hC : ‖jet α f p‖ ≤ C) :
    ‖jet α (scaledField ε f) p‖ ≤ max K C / ε := by
  unfold scaledField
  rw [Dilation.jet_smul (h.sub contDiffAt_const) (ε⁻¹),norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ he.le
  cases α with
  | nil =>
    exact (Metric.mem_closedBall.mp hK).trans (le_max_left _ _)
  | cons i β =>
    rw [Dilation.jet_centered h MHD.rest (by simp)]
    exact hC.trans (le_max_right _ _)

set_option maxHeartbeats 1600000 in
theorem buffered_physical_limit
    {ε η Ka r A₀ L R : ℝ} {N m : ℕ} {B : Box} {g : PressureRows.Chart}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hη : 0 < η) (heη : ε ≤ η/4)
    (hηa : η ≤ Ka) (ball : Ball Ka) (hΩ : Metric.ball MHD.rest η ⊆ MHD.Ω)
    (hr : 0 < r) (hA₀ : 0 ≤ A₀) (ha : 0 < B.start) {T : ℝ} (hT : B.start < T)
    (hN : m+6+Weights.sob 3 ≤ N)
    {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
    (hU : Greatest u)
    (hSpeed : SpeedBound (perturbedProblem ε ξ) MHD.metric (Metric.closedBall MHD.rest Ka) (7/4))
    {r₀ R₀ D₀ c j A : ℝ} {K₀ : Set Q}
    (hj : 0 < j) (hA : 0 ≤ A)
    (hK₀ : IsCompact K₀) (hReg : ∀ w ∈ K₀, (symbols g.e).RegularAt w)
    (hPhys : ∀ s ∈ Ioo B.start T, s ∈ physicalPrefixes (perturbedProblem ε ξ) B g)
    (hTube : ∀ s, ∀ hs : s ∈ Ioo B.start T,
      Top.Tube (through B s hs.1.le) g id MHD.rest r₀ R₀ D₀ c)
    (hRange : ∀ s, ∀ hs : s ∈ Ioo B.start T,
      (through B s hs.1.le).On (fun x => state g x ∈ K₀))
    (hFloor : ∀ s, ∀ hs : s ∈ Ioo B.start T, ∀ t ∈ Icc B.start s,
      j ≤ Top.μ (through B s hs.1.le) g t)
    (hSup : ∀ s, ∀ hs : s ∈ Ioo B.start T, ∀ t ∈ Icc B.start s,
      Hierarchy.sliceSup (through B s hs.1.le) g N A t)
    (hRoof : ∀ s ∈ Ioo B.start T, ∀ x ∈ Icc L R, ∃ Q : ℝ → ℝ,
      (∀ y, 0 < Q y) ∧ (∀ y z, Q y-Q z ≤ |y-z|/2) ∧
      (∀ y, |y-x| ≤ 2*r → s < Q y) ∧
      Cauchy.under (longRoof Q) ⊆ u.dom ∧
      MapsTo u.sol (Cauchy.under (longRoof Q)) (Metric.closedBall MHD.rest (η/4)))
    (hCover : ∀ s ∈ Ioo B.start T, ∀ x ∈ Icc (L-2*r) (R+2*r), ∀ y : FullAtlas.Y 2,
      (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
      let p := FullAtlas.event s x y
      (∃ z ∈ Icc B.lo B.hi, g.graph (event s z) = p) ∨
        (ContDiffAt ℝ ∞ u.sol p ∧ ∀ α : Word, α.length ≤ m+6 →
          ‖jet α (scaledField ε u.sol) p‖ ≤ A₀)) :
    ∃ h > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ t ∈ Icc T (T+h), ∀ x ∈ Icc L R, ∀ y : FullAtlas.Y 2,
      let p := FullAtlas.event t x y
      p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧
        (∀ α : Word, α.length ≤ m → ‖jet α (scaledField ε u.sol) p‖ ≤ C) := by
  let I := Ioo B.start T
  let b (s : I) := through B s.1 s.2.1.le
  obtain ⟨C,hC,hJet⟩ := Ordinary.cartesian_on_positive_family (b := b)
    (fun s => hTube s.1 s.2) hK₀ (fun s => hRange s.1 s.2) hReg hj
    (fun s => hFloor s.1 s.2) hA (fun s => hSup s.1 s.2) hN
  let A₁ := max A₀ (max (η/4) C / ε)
  have hA₁ : 0 ≤ A₁ := hA₀.trans (le_max_left _ _)
  apply physical_band_past_limit he he₁ hη heη hηa ball hΩ hr hA₁ ha.le hT m u hU hSpeed
  · intro s hs x hx
    obtain ⟨Q,hQ,hSlope,hSlab,hDom,hBall⟩ := hRoof s hs x hx
    exact ⟨Q,hQ,hSlope,fun y hy => hSlab y (hy.trans (by linarith only [hr])),hDom,
      fun p hp => Metric.closedBall_subset_closedBall (by linarith only [hηa,hη]) (hBall hp)⟩
  · intro s hs x hx z hz
    have htime : 0 < s := ha.trans hs.1
    obtain ⟨Q,hQ,hSlope,hSlab,hDom,hBall⟩ := hRoof s hs x hx
    have hx' : x+z 0 ∈ Icc (L-2*r) (R+2*r) :=
      ⟨by linarith only [hx.1,(abs_le.mp hz).1],by linarith only [hx.2,(abs_le.mp hz).2]⟩
    have hQx : s < Q (x+z 0) := hSlab _ (by rwa [add_sub_cancel_left])
    rw [centerJoin_event]
    have hP (y : FullAtlas.Y 2) : FullAtlas.event s (x+z 0) y ∈ Cauchy.under (longRoof Q) := by
      exact ⟨by simpa only [FullAtlas.time_event] using htime.le,by
        change Cartesian.time 2 (FullAtlas.event s (x+z 0) y) <
          Q (Cartesian.longitudinal 2 (FullAtlas.event s (x+z 0) y))
        simpa only [FullAtlas.time_event,FullAtlas.long_event] using hQx⟩
    let F := fun p : Cartesian.Space 2 =>
      0 < Cartesian.time 2 p ∧ p ∈ u.dom ∧
        u.sol p ∈ Metric.closedBall MHD.rest (η/4) ∧ ContDiffAt ℝ ∞ u.sol p ∧
        ∀ α : Word, α.length ≤ m+6 → ‖jet α (scaledField ε u.sol) p‖ ≤ A₁
    have hfull : ∀ y : FullAtlas.Y 2, F (FullAtlas.event s (x+z 0) y) := by
      apply CollarRoof.all_transverse_of_periodic (F := F) (show 0 < 2*Real.pi by positivity)
      · intro k
        exact CollarRoof.Development.smooth_data_periodic u ε A₁ (m+6) k
      · intro y hy
        let p := FullAtlas.event s (x+z 0) y
        have hMem := hP y
        have hVal := hBall hMem
        refine ⟨by simpa only [p,FullAtlas.time_event] using htime,hDom hMem,hVal,?_⟩
        rcases hCover s hs (x+z 0) hx' y hy with ⟨z',hz',hh⟩|⟨hsm,hExt⟩
        · have hreg := (physical_prefix_representation (hPhys s hs) hU htime
            (right_mem_Icc.mpr hs.1.le) hz')
          rw [hh] at hreg
          refine ⟨hreg.2.2,fun α hα => ?_⟩
          have hraw := hJet ⟨s,hs⟩ s (right_mem_Icc.mpr hs.1.le) z' hz' α hα
          have hraw' : ‖jet α u.sol p‖ ≤ C := by
            have hEq := (jet_congr hreg.2.1 α).self_of_nhds
            rwa [hh,hEq] at hraw
          exact (scaled_word_bound he hreg.2.2 hVal hraw').trans (le_max_right _ _)
        · exact ⟨hsm,fun α hα => (hExt α hα).trans (le_max_left _ _)⟩
    exact (hfull (fun j => z j.succ)).2

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.buffered_physical_limit
