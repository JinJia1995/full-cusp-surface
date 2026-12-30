import MHDFourCusp.GeneralEntranceCosts

/-!
# Uniform pressure strips at all four actual plane tips
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff

/-- Past pressure strip based at the physical limiting state. The
comparison solution on the lowered roof need not reach the tip. -/
structure Inlet (c : PlaneBounds) (i : Family) (b ε w r B J t a x : ℝ)
    (d : Localization.Profile) (R : ℝ → ℝ) (U : Profile) (z : State) (N : ℕ) : Prop where
  hb : b ∈ fields
  bg : Background R U b c.K
  face : PlaneFace i b d c.A c.s c.W c.E 1 c.r c.C ε R U t a x
  tip : Tip c i b ε a t d U z
  cost : Calibrated J i b d
  band : EntranceBand c i b ε w B t a x d R U N
  order : 1 ≤ N
  price : 0 < B
  radius : r ∈ Ioc 0 w
  room : ε^50 < r
  scale : gamma*(‖coord p‖*(B*ε)) ≤ 1
  slope : (B*r+B*r+2*c.C*ε)*J + gamma*(‖coord p‖*(B*ε)) ≤ 1/2
  strip : Pressure.Strip (calibrated i b ε d U z) (Ico (t-r) t) a r

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {β : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {c : PlaneBounds} {D A s L : ℝ}

theorem inlets (hb : ∀ p, β p ∈ fields) (hc : Continuous β)
    (hs : ∀ p x, c.D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (β p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n)) (N : ℕ) (hN : 1 ≤ N) :
    ∃ B > (0:ℝ), ∃ J > (1:ℝ), ∃ w > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p,
      ∀ {ρ t y x l R G U}, PlaneResult (β p) (φ p) ε ρ c (timingData (hb p) (hm p)) t y x l R G U →
      ∀ i, ∃ z, Inlet c i (β p) ε w r B J (t i) (y i) (x i) (timingData (hb p) (hm p) i) R U z N := by
  obtain ⟨w,hw,B,hB,choose⟩ := entrance_bands hb hc hm hf hs N
  obtain ⟨J,hJ,charge⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (common_calibration hb hc hs hm hf)).exists
  refine ⟨B,hB,J,hJ,w,hw,?_⟩
  filter_upwards [strip_radius c B J hw] with r hr
  have room : ∀ᶠ ε : ℝ in 𝓝 0, ε^50 < r :=
    (show ContinuousAt (fun x : ℝ => x^50) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hr.1.1)
  filter_upwards [choose,hr.2,room.filter_mono nhdsWithin_le_nhds] with ε band fee time
  intro p ρ t y x l R G U sol i
  have h := band p sol i
  have face := sol.actual.face i
  obtain ⟨z,hz⟩ := choose_tip face
  have actual := sol.actual.background
  exact ⟨z,hb p,actual,face,hz,charge i p,h,hN,hB,hr.1,time,fee.1,fee.2.2,
    h.calibration actual (hb p) hN hz hB.le (charge i p).reciprocal hr.1 fee.1 fee.2.1 fee.2.2⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.inlets
