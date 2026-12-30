import MHDFourCusp.HighCollarCauchyJets
import MHDFourCusp.TiltedClosedOldCollar

/-! The two side bands needed by the tilted restart are supplied by
the original Cauchy arrival construction. The statement is at actual
physical time, so it also applies to the localized tilted heights. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.PressureWord
open MHD.CartesianEnergy (Arrival perturbedProblem)
open FullBoundary (Development)
open scoped ContDiff Topology

theorem actual_closed_collar_words_from_arrival {i : Family} {ρ L V κ H : ℝ}
    (hSpec : Radius i κ H) (δ K : ℝ) (hδ : 0 < δ) (hK : 0 < K) (M : ℕ) :
    ∃ W > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ L₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r R F ζ B₀ m₀ : ℝ} {N q p₀ P n₀ : ℕ} {C' τ a x : Family → ℝ}
      {T : ℝ → ℝ} {U : PlaneRays.Profile} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)},
      FourEntrances N q ε D r R ρ L ζ F p₀ P C' T U τ a x d →
      EntranceStrip N q ρ u d w t →
      PlaneGap ε 1 R ρ L U τ a x i w →
      Arrival N q F p₀ T U u → RegularCost.Reference N ε B₀ m₀ L₀ n₀ T U τ x →
      (∃ Z, Regional.Control ε Z V) →
      260 ≤ q → M+9 ≤ N → δ ≤ ρ/4 →
      ∀ s ∈ interior (Times ε τ i), ∀ b ∈ Icc s (s+2*ε^50),
      ∀ X (y : FullAtlas.Y 2),
        (|X-w.Φ (s,-δ)| ≤ W ∨ |X-w.Φ (s,δ)| ≤ W) →
        let p := FullAtlas.event b X y
        p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall MHD.rest K ∧
          ContDiffAt ℝ ∞ u.sol p ∧
          (∀ β : Word, β.length ≤ M →
            ‖jet β (MHD.GraphVector.normalizedOld ε u.sol) p‖ ≤ C) ∧
          ∀ β : Word, β.length ≤ M → ‖jet β u.sol p‖ ≤ C := by
  obtain ⟨W,hW,C,hC,hAll⟩ := cauchy_collar_fixed_width (ρ := ρ) (L := L) (V := V)
    hSpec δ hδ M
  let W' := min W (lo i*δ^3/64)
  have hW' : 0 < W' := lt_min hW (by have := lo_pos i; positivity)
  refine ⟨W',hW',C+‖MHD.rest‖,add_nonneg hC (norm_nonneg _),fun L₀ => ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε*C ≤ K := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hc : ContinuousAt (fun ε : ℝ => ε*C) 0 := continuousAt_id.mul continuousAt_const
    exact (hc.eventually_lt continuousAt_const (by simpa using hK)).mono fun _ he => he.le
  filter_upwards [hAll L₀,Ioc_mem_nhdsGT zero_lt_one,hsmall] with ε hCollar he hAmp
  intro D r R F ζ B₀ m₀ N q p₀ P n₀ C' τ a x T U d ξ u w t h entry hg arr ref hV hq hN hw
    s hs b hb X y hx
  have hs₀ : 0 < s :=
    (by norm_num : (0:ℝ)<73).trans_le
      ((h.ready.formation.late i).trans (h.time.control (interior_subset hs)).1.1.le)
  obtain ⟨l,hl,hX'⟩ : ∃ l : ℝ, |l| = δ ∧ |X-w.Φ (s,l)| ≤ W' := by
    rcases hx with hL|hR
    · exact ⟨-δ,by rw [abs_neg,abs_of_pos hδ],hL⟩
    · exact ⟨δ,abs_of_pos hδ,hR⟩
  have hX : |X-w.Φ (s,l)| ≤ W := hX'.trans (min_le_left _ _)
  have hbase : ContDiffAt ℝ ∞ u.sol (FullAtlas.event s X y) := by
    have hS := centered_plane_slab h entry hg hδ hw (interior_subset hs)
      (show δ/2 ≤ |l| by rw [hl]; linarith only [hδ]) hl.le
    have hx0 := abs_le.mp (hX'.trans (show W' ≤ lo i*δ^3/64 from min_le_right _ _))
    exact (actual_slab_point entry hδ hw (interior_subset hs)
      (hS X ⟨by linarith only [hx0.1],by linarith only [hx0.2]⟩) y).2
  let v := fun t : ℝ => FullAtlas.event t X y
  have hopen (t : ℝ) (ht : t ∈ Ioc s (s+2*ε^50)) :
      v t ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol (v t) ∧
        ∀ β : Word, β.length ≤ M →
          ‖jet β (MHD.GraphVector.normalizedOld ε u.sol) (v t)‖ ≤ C := by
    have htime : Cartesian.time 2 (v t)-s ∈ Ioc 0 (2*ε^50) := by
      rw [show Cartesian.time 2 (v t) = t from FullAtlas.time_event _ _ _]
      exact ⟨sub_pos.mpr ht.1,by linarith only [ht.2]⟩
    have hX' : |Cartesian.longitudinal 2 (v t)-w.Φ (s,l)| ≤ W := by
      rw [show Cartesian.longitudinal 2 (v t) = X from FullAtlas.long_event _ _ _]
      exact hX
    exact hCollar h entry hg arr ref hV hq hN hw s hs l
      (by rw [hl]; linarith only [hδ]) hl.le (v t) htime hX'
  obtain ⟨hd,hs,hJ⟩ := MHD.GraphVector.closed_old_normalized_tent u ε s (2*ε^50) X C y
    hs₀ (mul_pos (by norm_num) (pow_pos he.1 50)) M hbase hopen b hb
  have hh := MHD.GraphVector.physical_tent_from_normalized_old u.sol ε C K he.1 he.2 hC hAmp
    (v b) hs M hJ
  exact ⟨hd,hh.1,hs,fun β hβ => (hJ β hβ).trans (le_add_of_nonneg_right (norm_nonneg _)),hh.2⟩

end MHDFourCusp.Terminal.EntranceCell
#print axioms MHDFourCusp.Terminal.EntranceCell.actual_closed_collar_words_from_arrival
