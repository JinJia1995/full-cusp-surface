import MHDFourCusp.RestartBandRoof

/-! The induction constraint on a regular subgraph of one Cauchy
development. Completeness of the subgraph traps the backward material
path; no differentiability of the greatest solution outside the
subgraph enters the argument. -/
set_option autoImplicit false

namespace MHDFourCusp.CollarRoof
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary Set
open MHD MHD.CartesianEnergy
open scoped ContDiff Topology

variable {ε K : ℝ} {ξ : PressureEnergy.Space → State}
local notation "P" => perturbedProblem ε ξ

theorem magnetic_under_roof {R : ℝ → ℝ} (hR : ∀ x, 0 < R x)
    (hSlope : ∀ x y, R x-R y ≤ |x-y|/2)
    (u : Development P) (ball : Ball K)
    (hDom : Cauchy.under (longRoof R) ⊆ u.dom)
    (hBall : MapsTo u.sol (Cauchy.under (longRoof R)) (Metric.closedBall rest K))
    (hReg : ∀ p ∈ Cauchy.under (longRoof R), 0 < time 2 p → ContDiffAt ℝ 2 u.sol p)
    (hξ : ∀ z, Divergence.datumDiv ξ z = 0) :
    ∀ p ∈ Cauchy.under (longRoof R), MaterialPath.physicalDiv u p = 0 := by
  let D := Cauchy.under (longRoof R)
  have adm := admissible_long hR hSlope
  let d : Development P := {
    dom := D
    sol := u.sol
    nonneg := fun _ hp => hp.1
    relative := adm.relative
    initial := fun p hp => ⟨hp.ge,hp.trans_lt (hR _)⟩
    segment := by
      intro p hp v hv
      change 0 ≤ time 2 (vertical p v) ∧ time 2 (vertical p v) < R (longitudinal 2 (vertical p v))
      simp only [vertical,FullAtlas.time_event,FullAtlas.long_event]
      exact ⟨hv.1,hv.2.trans_lt hp.2⟩
    periodic := by
      intro j p
      change (0 ≤ time 2 (p+(P).period j • e (some j.succ)) ∧
        time 2 (p+(P).period j • e (some j.succ)) < R (longitudinal 2 (p+(P).period j • e (some j.succ)))) ↔
        (0 ≤ time 2 p ∧ time 2 p < R (longitudinal 2 p))
      rw [time_shift,long_shift]
    shift := fun j p hp => u.shift j p (hDom hp)
    safe := fun p hp => u.safe (hDom hp)
    trace := fun p hp => u.trace p hp
    smooth := fun p hp => u.smooth p (hDom hp)
    solves := fun p hp ht => u.solves p (hDom hp) ht
    complete := complete_below_graph (Cauchy.top (longRoof R))
      (by norm_num : (0:ℝ) < 7/4) (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num)
      adm.slope (fun p h₁ h₂ => ball.speed ε ξ _ (hBall ⟨h₁,h₂⟩)) }
  exact MaterialPath.constraint_from_perturbation d (Subset.refl _) hReg
    (by rw [unwrap]; exact hξ)

end MHDFourCusp.CollarRoof

#print axioms MHDFourCusp.CollarRoof.magnetic_under_roof

namespace MHDFourCusp.CollarRoof
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary Set
open MHD MHD.CartesianEnergy
open scoped ContDiff Topology

variable {ε K : ℝ} {ξ : PressureEnergy.Space → State}
local notation "P" => perturbedProblem ε ξ

/-- Attach a short tent inside the smooth buffer. Its slopes, not any
global smoothness property of the ambient development, give a complete
backward domain of dependence for material transport. -/
theorem magnetic_in_buffered_tent {R : ℝ → ℝ}
    (hR : ∀ x, 0 < R x) (hSlope : ∀ x y, R x-R y ≤ |x-y|/2)
    {s L U b : ℝ} (hLU : L < U)
    (hEntrance : ∀ x ∈ Icc L U, s < R x)
    (u : Development P) (ball : Ball K)
    (hOld : ∀ p ∈ Cauchy.under (longRoof R), p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest K)
    (hReg : ∀ p ∈ Cauchy.under (longRoof R), 0 < time 2 p → ContDiffAt ℝ 2 u.sol p)
    (hBand : ∀ t ∈ Ioo s b, ∀ x ∈ Icc L U, ∀ y : Y 2,
      let p := FullAtlas.event t x y
      p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest K ∧ ContDiffAt ℝ 2 u.sol p)
    (hξ : ∀ z, Divergence.datumDiv ξ z = 0)
    {t x : ℝ} (y : Y 2) (ht : t ∈ Ioo s b) (ht₀ : 0 < t)
    (hl : L + 2*(t-s) < x) (hr : x + 2*(t-s) < U) :
    Divergence.divB u.sol (FullAtlas.event t x y) = 0 := by
  let c := (L+U)/2
  let r := (U-L)/2
  have hrad : 0 < r := div_pos (sub_pos.mpr hLU) (by norm_num)
  have hIn {z : ℝ} (hz : |z-c| ≤ r) : z ∈ Icc L U := by
    have h := abs_le.mp hz
    dsimp [c,r] at h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hSlab (z : ℝ) (hz : |z-c| ≤ r) := hEntrance z (hIn hz)
  let Q := joined R s c r (b-s)
  have band {p : Space 2} (hs : s < time 2 p) (hb : time 2 p < s+(b-s))
      (hx : |longitudinal 2 p-c| < r) :
      p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest K ∧ ContDiffAt ℝ 2 u.sol p := by
    have h := hBand _ ⟨hs,by linarith only [hb]⟩ _ (hIn hx.le) (transverse p)
    rwa [event_coordinates] at h
  obtain ⟨hP,hS,hD,hCore⟩ :=
    known_band_raises_roof (H := b-s) u hR hSlope hrad hSlab hOld
      (fun _ hs hb hx => ⟨(band hs hb hx).1,(band hs hb hx).2.1⟩)
  have hr' (p) (hp : p ∈ Cauchy.under (longRoof Q)) (hp₀ : 0 < time 2 p) :
      ContDiffAt ℝ 2 u.sol p := by
    by_cases ho : p ∈ Cauchy.under (longRoof R)
    · exact hReg p ho hp₀
    · have hq := joined_new hSlope hrad hSlab hp ho
      have hz := zone_in_rectangle hq
      exact (band hq.1 hz.1.2 hz.2).2.2
  have hp : FullAtlas.event t x y ∈ Cauchy.under (longRoof Q) := by
    refine ⟨by simpa only [FullAtlas.time_event] using ht₀.le,?_⟩
    change time 2 (FullAtlas.event t x y) < Q (longitudinal 2 (FullAtlas.event t x y))
    rw [FullAtlas.time_event,FullAtlas.long_event]
    apply hCore t (by linarith only [ht.2]) x
    have h : |x-c| < r-2*(t-s) := by
      rw [abs_lt]
      dsimp [c,r]
      exact ⟨by linarith only [hl],by linarith only [hr]⟩
    linarith only [h]
  have hm := magnetic_under_roof hP hS u ball (fun p hp => (hD p hp).1)
    (fun p hp => (hD p hp).2) hr' hξ _ hp
  exact (MaterialPath.physicalDiv_eq u (hD _ hp).1 (by simpa only [FullAtlas.time_event] using ht₀)).symm.trans hm

end MHDFourCusp.CollarRoof

#print axioms MHDFourCusp.CollarRoof.magnetic_in_buffered_tent

