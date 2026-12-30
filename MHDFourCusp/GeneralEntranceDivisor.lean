import MHDFourCusp.GeneralEntranceSignal

/-!
# A lower bound independent of amplitude for the actual pressure change
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryDivisor) "Σ₁" => Sample c i B J N k n

def gap (s : Σ₁) (y : Point) := spacing s.ray (planeProj y)
def divisor (s : Σ₁) := step normalIndex s.signal

theorem travel_label (s : Σ₁) {y : Point} (h : ContDiffAt ℝ ∞ s.ray (planeProj y)) :
    fderiv ℝ s.travel y db = s.gap y • db := by
  have hp := h.differentiableAt (by simp)
  have hd : DifferentiableAt ℝ s.position y := hp.comp y planeProj.differentiableAt
  rw [travel,change_diff hd,PressureRows.label_b,position,
    fderiv_comp y hp planeProj.differentiableAt,planeProj.fderiv,
    ContinuousLinearMap.comp_apply,show planeProj db = (0,1) from planeProj_long,sub_smul,one_smul,
    add_sub_cancel]
  rfl

theorem travel_regular (s : Σ₁) : ContDiffAt ℝ ∞ s.travel s.raw :=
  change_smooth s.position_local.self_of_nhds

theorem field_regular (s : Σ₁) : ContDiffAt ℝ ∞ s.V (s.travel s.raw) :=
  s.travel_map.symm ▸ s.smooth _ s.actual

theorem smooth_signal (s : Σ₁) : ContDiffAt ℝ ∞ s.signal s.raw :=
  s.read.contDiff.contDiffAt.comp s.raw
    ((s.field_regular.comp s.raw s.travel_regular).sub contDiffAt_const)

theorem divisor_formula (s : Σ₁) :
    s.divisor s.raw = s.gap s.raw * gradient i s.b s.ε s.V s.physical := by
  have v := (s.field_regular.differentiableAt (by simp)).hasFDerivAt
  have f := (s.travel_regular.differentiableAt (by simp)).hasFDerivAt
  have df := s.read.hasFDerivAt.comp s.raw ((v.comp s.raw f).sub_const s.z)
  change fderiv ℝ s.signal s.raw db = _
  change fderiv ℝ (s.read ∘ fun y => (s.V ∘ s.travel) y - s.z) s.raw db = _
  rw [df.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    s.travel_label s.local_ray.here,map_smul,map_smul,smul_eq_mul,s.travel_map]
  rfl

theorem positive_gap (s : Σ₁) : 0 < s.gap s.raw := by
  rw [gap,s.proj]; exact (s.ready.inlet.original s.old).2.2.1

theorem comparison (s : Σ₁) :
    let A := jac i s.b s.ε s.U (s.u,s.a₀)
    A/2 < s.divisor s.raw ∧ s.divisor s.raw < 2*A := by
  intro A
  let G := planeGap i s.b s.ε s.a s.r s.d s.U s.z (s.u,s.m)
  let v := gradient i s.b s.ε s.V s.physical
  have pos : 0 < A := s.ready.inlet.jac_pos s.old
  have small : G*v ∈ Ioo (1/2:ℝ) 2 := s.ready.change s.time s.pressure.le s.θ
  have hx : G = s.gap s.raw/A := by
    rw [gap,s.proj]
    exact s.ready.inlet.spacing_formula s.old
  have eq : s.divisor s.raw = A*(G*v) := by
    rw [s.divisor_formula,hx,← mul_assoc,mul_div_cancel₀ _ pos.ne']
  rw [eq]
  constructor
  · linarith only [mul_lt_mul_of_pos_left small.1 pos]
  · linarith only [mul_lt_mul_of_pos_left small.2 pos]

theorem divisor_range (s : Σ₁) :
    s.divisor s.raw ∈ Icc (1/(4*J)) (3*J) := by
  have fee := s.ready.inlet.cost
  have jac : let A := General.jac i s.b s.ε s.U (s.u,s.a₀)
             ratio i s.d/2 ≤ A ∧ A ≤ 3*ratio i s.d/2 := s.ready.inlet.jac_bounds s.old
  have h₁ := reciprocal_bounds (ratio_pos i s.d) (zero_lt_one.trans fee.one) fee.inverse
  have hh : 1/(4*J) = (1/J)/4 := by rw [div_div,mul_comm J]
  rw [hh]
  constructor
  · linarith only [h₁,jac.1,s.comparison.1]
  · linarith only [fee.length,jac.2,s.comparison.2]

theorem divisor_pos (s : Σ₁) : 0 < s.divisor s.raw :=
  (half_pos (s.ready.inlet.jac_pos s.old)).trans s.comparison.1

theorem signal_eq (s : Σ₁) : s.signal s.raw = s.l := by
  rw [signal,s.observed_at]
  exact (s.ready.locate s.time s.label.le s.θ).2.1

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.travel_label
#print axioms MHDFourCusp.MHD.General.Entry.Sample.travel_regular
#print axioms MHDFourCusp.MHD.General.Entry.Sample.field_regular
#print axioms MHDFourCusp.MHD.General.Entry.Sample.smooth_signal
#print axioms MHDFourCusp.MHD.General.Entry.Sample.divisor_formula
#print axioms MHDFourCusp.MHD.General.Entry.Sample.positive_gap
#print axioms MHDFourCusp.MHD.General.Entry.Sample.comparison
#print axioms MHDFourCusp.MHD.General.Entry.Sample.divisor_range
#print axioms MHDFourCusp.MHD.General.Entry.Sample.divisor_pos
#print axioms MHDFourCusp.MHD.General.Entry.Sample.signal_eq
