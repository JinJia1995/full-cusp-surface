import MHDFourCusp.GeneralEntranceWords
import MHDFourCusp.GeneralEntranceOpen

/-!
# Uniform samples in the characteristic coordinates of the chosen physical point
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

/-- A sample of an actual smooth solution at the point of the old ray
selected by the perturbed pressure. All bounds will be uniform in this type.
In particular no bound is allowed to depend on the transverse point. -/
structure Sample (c : PlaneBounds) (i : Family) (B J : ℝ) (N k n : ℕ) where
  b : ℝ
  ε : ℝ
  w : ℝ
  r : ℝ
  ρ : ℝ
  t : ℝ
  a : ℝ
  x : ℝ
  d : Localization.Profile
  R : ℝ → ℝ
  U : Profile
  z : State
  V : Field
  ready : Prepared c i b ε w r ρ B J t a x d R U z V N k n
  accurate : Accurate B J ε ρ n
  smooth : ∀ X ∈ Comparison.Cylinder c.W ε t x, ContDiffAt ℝ ∞ V X
  u : ℝ
  l : ℝ
  θ : FullCover.Angles
  time : u ∈ outerTimes t ε r
  label : |l| < ρ/2

namespace Sample

variable (s : Sample c i B J N k n)

def m := oldMark i s.b s.ε s.a s.r s.ρ s.d s.U s.z s.V s.θ s.u s.l
def a₀ := originalLabel i s.b s.ε s.a s.r s.d s.U s.z (s.u,s.m)
def raw := event s.u s.a₀ s.θ
def physical := surfacePoint i s.b s.ε s.a s.r s.d s.U s.z s.θ (s.u,s.m)
def target := event s.u s.l s.θ
def ray := X s.U i
def state := pulled s.U s.ray

theorem pos : 0 < s.ε := s.ready.inlet.band.amplitude
theorem unit : s.ε ≤ 1 := s.ready.fee.unit
theorem pressure : |s.m| < s.ρ := (s.ready.locate s.time s.label.le s.θ).1
theorem width : |s.m| < pressureWidth J s.r := s.pressure.trans s.ready.width.2
theorem old : (s.u,s.m) ∈ opening J s.r s.t := inside_time s.pos s.time s.width
theorem actual : s.physical ∈ Comparison.Cylinder c.W s.ε s.t s.x :=
  s.ready.inlet.point_mem s.time s.width s.θ
theorem proj : planeProj s.raw = (s.u,s.a₀) := planeProj_event _ _ _

theorem reached : Attained s.R s.U i s.u s.a₀ := (s.ready.inlet.original s.old).2.1
theorem mix : Mixed.Bounds i s.U s.ray (s.u,s.a₀) N 3 B s.ε :=
  (s.ready.inlet.original s.old).2.2.2.1
theorem close : ‖s.state (s.u,s.a₀) - background s.b‖ ≤ B*s.ε :=
  (s.ready.inlet.original s.old).2.2.2.2.1

theorem near : ∀ᶠ y in 𝓝 (s.u,s.a₀), CharacteristicAt i s.U s.ray y ∧
    SolutionAt s.b s.U (graph s.ray y) ∧ ContDiffAt ℝ ∞ s.U (graph s.ray y) ∧
    ContDiffAt ℝ ∞ s.ray y := by
  have hi : s.a₀ ∈ Ioo (s.a-s.r) (s.a+s.r) :=
    (s.ready.inlet.leaf (Ioo_subset_Ico_self s.old.1) s.width).1
  have ht : s.u ∈ Ioo (s.t-s.r) s.t := s.old.1
  have sub := s.ready.inlet.radius.2
  filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (isOpen_Ioo.mem_nhds hi)] with y hy
  have att : Attained s.R s.U i y.1 y.2 :=
    (s.ready.inlet.band.strip y.1 ⟨(sub_le_sub_left sub _).trans hy.1.1.le,hy.1.2⟩ _
      (abs_le.mpr ⟨by linarith only [hy.2.1,sub],by linarith only [hy.2.2,sub]⟩)).2.2.1
  exact ⟨att.characteristic,s.ready.inlet.bg.physical _ att.below,
    (s.ready.inlet.bg.smooth _ att.below).self_of_nhds,att.travel.smooth⟩

theorem smooth_ray : Mixed.Local s.ray (s.u,s.a₀) :=
  s.near.mono (fun _ h => h.2.2.2)

theorem smooth_state (l : Slot) : Mixed.Local (fun y => s.state y l) (s.u,s.a₀) := by
  unfold Mixed.Local
  filter_upwards [s.near] with y hy
  exact (coord l).contDiff.contDiffAt.comp (f := s.state) y
    (hy.2.2.1.comp _ (contDiffAt_fst.prodMk hy.2.2.2))

theorem smooth_amplitude : Mixed.Local (amplitude i s.U s.ray) (s.u,s.a₀) := by
  unfold Mixed.Local
  filter_upwards [s.near] with y h
  have hd := (h.2.2.1.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : Commuted.Point)))
  exact (Commuted.D_smooth (0,1) h.2.2.2).mul
    ((((magnetosonicRow_smooth i h.2.1.admissible).comp _ h.2.2.1).clm_apply hd).comp _
      (contDiffAt_fst.prodMk h.2.2.2))

theorem smooth_weak (j : Family) : Mixed.Local (weak i s.U s.ray j) (s.u,s.a₀) := by
  by_cases hj : j = i
  · subst j
    rw [PlaneEquations.weak_self]
    exact Eventually.of_forall fun _ => contDiffAt_const
  unfold Mixed.Local
  filter_upwards [s.near] with y h
  exact (h.1.transport h.2.1 hj h.2.2.1 h.2.2.2).smoothW

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.pos
#print axioms MHDFourCusp.MHD.General.Entry.Sample.unit
#print axioms MHDFourCusp.MHD.General.Entry.Sample.pressure
#print axioms MHDFourCusp.MHD.General.Entry.Sample.width
#print axioms MHDFourCusp.MHD.General.Entry.Sample.old
#print axioms MHDFourCusp.MHD.General.Entry.Sample.actual
#print axioms MHDFourCusp.MHD.General.Entry.Sample.proj
#print axioms MHDFourCusp.MHD.General.Entry.Sample.reached
#print axioms MHDFourCusp.MHD.General.Entry.Sample.mix
#print axioms MHDFourCusp.MHD.General.Entry.Sample.close
#print axioms MHDFourCusp.MHD.General.Entry.Sample.near
#print axioms MHDFourCusp.MHD.General.Entry.Sample.smooth_ray
#print axioms MHDFourCusp.MHD.General.Entry.Sample.smooth_state
#print axioms MHDFourCusp.MHD.General.Entry.Sample.smooth_amplitude
#print axioms MHDFourCusp.MHD.General.Entry.Sample.smooth_weak
