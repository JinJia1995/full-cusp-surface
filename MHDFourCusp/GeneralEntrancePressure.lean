import MHDFourCusp.GeneralEntranceLip

/-!
# The pressure and its label derivative on the actual open band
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
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}


theorem EntranceBand.read_pressure (h : EntranceBand c i b ε w B t a x d R U N)
    (bg : Background R U b c.K) (hN : 1 ≤ N)
    (hi : PlaneRate.Incoming i U (X U i) b a t z v vel)
    (hu : u ∈ Ico (t-w) t) (hy : |y-a| ≤ w) :
    |rayPressure i U (u,y)-z p| ≤ B*ε*|y-a|+B*ε^3*(t-u) ∧
    |Commuted.L (rayPressure i U) (u,y)-v*(gamma*z p)| ≤ B*ε*|y-a|+B*ε*(t-u) := by
  constructor
  · refine compare_tip hu hy ?_ (((coord p).continuous.tendsto z).comp hi.value)
    intro s hs y' hy'
    obtain ⟨_,_,att,_,mix,_⟩ := h.strip s hs y' hy'
    exact ⟨(rayPressure_smooth bg att).differentiableAt (by simp),
      mix (.stateLabel p) 0 0 (by omega),mix (.stateTime p) 0 0 (by omega)⟩
  · refine compare_tip hu hy ?_ (pressure_trace hi)
    intro s hs y' hy'
    obtain ⟨_,_,att,_,mix,_⟩ := h.strip s hs y' hy'
    have h' := (rayPressure_smooth bg att).fderiv_right (m := 1) (by decide)
    exact ⟨(h'.clm_apply contDiffAt_const).differentiableAt (by decide),
      mix (.stateLabel p) 1 0 (by omega),mix (.stateLabel p) 0 1 (by omega)⟩

theorem EntranceBand.background_trace (h : EntranceBand c i b ε w B t a x d R U N)
    (hi : PlaneRate.Incoming i U (X U i) b a t z v vel) :
    ‖z-background b‖ ≤ B*ε := by
  have hw := (pow_pos h.amplitude 50).trans h.reach
  refine le_of_tendsto ((hi.value.sub_const (background b)).norm) ?_
  filter_upwards [Ico_mem_nhdsLT (sub_lt_self t hw)] with u hu
  exact (h.strip u hu a (by simpa using hw.le)).2.2.2.2.2.1

theorem EntranceBand.quadratic (h : EntranceBand c i b ε w B t a x d R U N)
    (face : PlaneFace i b d c.A c.s c.W c.E 1 c.r c.C ε R U t a x)
    (hu : u ∈ Ico (t-w) t) (hy : |y-a| ≤ w) :
    min (d.k/2) (d.curvature/4) * (ε*(t-u)+(y-a)^2) ≤ spacing (X U i) (u,y) ∧
    spacing (X U i) (u,y) ≤ max (3*d.k/2) (3*d.curvature/4) * (ε*(t-u)+(y-a)^2) := by
  obtain ⟨_,_,_,_,_,_,_,eq,_,jet,cusp,_⟩ := face.cusp
  have near : |y-d.a₀| ≤ c.r :=
    (abs_sub_le y a d.a₀).trans (by linarith only [hy,h.radius])
  exact eq.quadratic jet cusp h.amplitude (h.strip u hu y hy).2.1.1
    ⟨by linarith only [(abs_le.mp near).1],by linarith only [(abs_le.mp near).2]⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.EntranceBand.read_pressure
#print axioms MHDFourCusp.MHD.General.EntranceBand.background_trace
#print axioms MHDFourCusp.MHD.General.EntranceBand.quadratic
