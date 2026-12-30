import MHDFourCusp.TiltedMovingPacked
import MHDFourCusp.TiltedMovingRates
import MHDFourCusp.TiltedMovingPrimitive
import MHDFourCusp.TiltedChartResidue

/-!
# The physical position and its true differential

The regular time derivative is Λ − J σ, including the multiplier term.
The simplification to Λ applies only on the contact set after taking
the left trace. The horizontal derivative uses the two components of
the measured tilt, and the longitudinal derivative is the spacing.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7300
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart Axis dy D db Eigen)
open Divergence (dt)
open CartesianEnergy (perturbedProblem)
open Roof (terminal inset slab below)
open scoped ContDiff

variable {ε t₀ κ r k : ℝ} {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    {a b : Strip.Point 2} {q q₀ : Chart} {i : Family} {w : Budget}
    {z : Angles} {T : Angles → ℝ} {Y : Angles → Point}

namespace Lifted

def timeAxis : X →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Roof.Base

def longAxis : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Angles ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Roof.Base)

def angleAxis (j : Fin 2) : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.fst ℝ Angles ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Roof.Base))

def axes : X →L[ℝ] Point :=
  timeAxis.smulRight dt + longAxis.smulRight db +
    (angleAxis 0).smulRight (dy 0) + (angleAxis 1).smulRight (dy 1)

theorem point_deriv (t₀ : ℝ) (v : X) : HasFDerivAt (point t₀) axes v := by
  have eq : point t₀ = fun w => axes w + t₀ • dt := by
    funext w j
    change (atLabel (t₀+w.1) (Fin.cases w.2.2 w.2.1)) j =
      (w.1 • dt + w.2.2 • db + w.2.1 0 • dy 0 + w.2.1 1 • dy 1 + t₀ • dt) j
    cases j with
    | none => simp [atLabel,dt,dy,db,Divergence.dx,Cartesian.e,add_comm]
    | some j =>
      cases j using Fin.cases with
      | zero => simp [atLabel,dt,dy,db,Divergence.dx,Cartesian.e,Pi.single_apply]
      | succ k => fin_cases k <;> simp [atLabel,dt,dy,db,Divergence.dx,Cartesian.e,Pi.single_apply] <;> rfl
  rw [eq]
  exact axes.hasFDerivAt.add_const _

def row (e : Eigen) (f : Q) : X →L[ℝ] ℝ :=
  (ValueRate.rhs (symbols e) f).2 • timeAxis + f.2.1.1 • longAxis +
    f.2.1.2 0 • angleAxis 0 + f.2.1.2 1 • angleAxis 1

theorem row_smooth {e : Eigen} {f : Q} (h : (symbols e).RegularAt f) :
    ContDiffAt ℝ ∞ (row e) f := by
  have hi : ContDiffAt ℝ ∞ (fun z : Q => z) f := contDiffAt_id
  have tilt (j : Fin 2) : ContDiffAt ℝ ∞ (fun z : Q => z.2.1.2 j) f :=
    (contDiff_apply ℝ ℝ j).contDiffAt.comp _ hi.snd.fst.snd
  exact ((((ValueRate.rhs_smooth h).snd.smul contDiffAt_const).add
    (hi.snd.fst.fst.smul contDiffAt_const)).add ((tilt 0).smul contDiffAt_const)).add
    ((tilt 1).smul contDiffAt_const)

theorem position_deriv {v : X} (sm : Smooth q (point t₀ v)) :
    HasFDerivAt (lift t₀ q.Φ) (row q.e (state q (point t₀ v))) v := by
  let x := point t₀ v
  have eq : (fderiv ℝ q.Φ x).comp axes = row q.e (state q x) := by
    have ht : fderiv ℝ q.Φ x dt = (ValueRate.rhs (symbols q.e) (state q x)).2 :=
      position_speed sm
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ q.Φ x (w.1 • dt + w.2.2 • db + w.2.1 0 • dy 0 + w.2.1 1 • dy 1) =
      (ValueRate.rhs (symbols q.e) (state q x)).2 * w.1 + q.J x * w.2.2 +
        q.K 0 x * w.2.1 0 + q.K 1 x * w.2.1 1
    rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,ht]
    simp only [Chart.J,Chart.K,D,smul_eq_mul]
    ring
  have d := (sm.graph.differentiableAt (by simp)).hasFDerivAt.comp v (point_deriv t₀ v)
  rw [show (fderiv ℝ q.Φ (point t₀ v)).comp axes = row q.e (state q (point t₀ v)) from eq] at d
  exact d

end Lifted

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

theorem position_deriv (started : 0 < t₀) (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (g : Continuous T)
    {v : X} (hv : v ∈ below T (a 0) (b 0)) :
    HasFDerivAt h.position (Lifted.row q₀.e (h.field v)) v := by
  let z := v.2.1
  let d := h.trial z
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up
    (show v.2.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hv.2.2) z
  have hs : v.1 ∈ Ico 0 d.T := ⟨hv.1.le,hv.2.1.trans_eq ((h.stop z).symm.trans (h.time z))⟩
  let δ : X := (0,offset z y,0)
  have base : v+δ = (v.1,Lifted.side y.val,y.val 0) := by
    ext j <;> simp [δ,z,lab,offset,Lifted.side]
  have same : h.position =ᶠ[𝓝 v] fun w => Lifted.lift t₀ d.q.Φ (w+δ) := by
    filter_upwards [h.joint_germ lo up g hv] with x hx
    exact (congrArg Prod.fst hx).trans (Lifted.lift_period (t₀ := t₀)
      (h.periodic z) phase x).symm
  have unit := center_speed (κ := κ) (p := h.p z) phase y (fun _ => rfl)
  have pt : Lifted.point t₀ (v+δ) = d.F (atLabel v.1 y) := by
    rw [base,Lifted.direct,d.clock,unit,mul_one]
  have sm : Smooth d.q (Lifted.point t₀ (v+δ)) := by
    rw [pt]
    exact (d.data _ hs y).1
  have read : h.field v = state d.q (Lifted.point t₀ (v+δ)) := by
    rw [pt]
    have e := congrArg Prod.snd (h.joint_read started z phase hs)
    rw [lab] at e
    exact e
  have der := (Lifted.position_deriv sm).comp v
    ((hasFDerivAt_id (𝕜 := ℝ) v).add_const δ)
  rw [d.row,← read,ContinuousLinearMap.comp_id] at der
  exact der.congr_of_eventuallyEq same

theorem terminal_matches (started : 0 < t₀) (z : Angles) {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j)
    {x : Icc a b → ℝ} {Z : Icc a b → Q} {R : Icc a b → State} {A : Icc a b → ℝ}
    (trace : DomainTrace u (h.trial z).q (h.trial z).F (h.trial z).T (h.sheet z).G x Z R A) :
    terminal T h.position (z,y.val 0) = x y ∧ terminal T h.field (z,y.val 0) = Z y ∧
    Tendsto (fun r => h.position (inset T r (z,y.val 0))) (𝓝[<] 0)
      (𝓝 (terminal T h.position (z,y.val 0))) := by
  have live : ∀ᶠ s : ℝ in 𝓝[<] (h.trial z).T, s ∈ Ico 0 (h.trial z).T :=
    Ico_mem_nhdsLT (h.trial z).pos
  have ht := (h.approach z).eventually live
  have px : Tendsto (fun r => h.position (inset T r (z,y.val 0))) (𝓝[<] 0) (𝓝 (x y)) := by
    refine ((trace.position.tendsto_at y).comp (h.approach z)).congr' ?_
    filter_upwards [ht] with r hr
    rw [Roof.inset_eq]
    exact (congrArg Prod.fst (h.joint_read started z phase hr)).symm
  have pz : Tendsto (fun r => h.field (inset T r (z,y.val 0))) (𝓝[<] 0) (𝓝 (Z y)) := by
    refine ((trace.packed.tendsto_at y).comp (h.approach z)).congr' ?_
    filter_upwards [ht] with r hr
    rw [Roof.inset_eq]
    exact (congrArg Prod.snd (h.joint_read started z phase hr)).symm
  have eq : terminal T h.position (z,y.val 0) = x y := px.limUnder_eq
  exact ⟨eq,pz.limUnder_eq,by rw [eq]; exact px⟩

theorem terminal_position (started : 0 < t₀) (z : Angles) :
    terminal T h.position (z,h.label z) = PressureRows.label (Y z) := by
  have anchor := h.anchor z
  rw [h.chart,h.map,h.time] at anchor
  have obs := PressureRows.label.continuous.continuousAt.tendsto.comp (anchor.comp (h.approach z))
  have live : ∀ᶠ s : ℝ in 𝓝[<] (h.trial z).T, s ∈ Ico 0 (h.trial z).T :=
    Ico_mem_nhdsLT (h.trial z).pos
  apply Tendsto.limUnder_eq
  refine obs.congr' ?_
  filter_upwards [(h.approach z).eventually live] with r hr
  change PressureRows.label ((h.trial z).q.graph
    ((h.trial z).F (atLabel (T z+r) (h.center z)))) = h.position (inset T r (z,h.label z))
  rw [Roof.inset_eq,Chart.graph_label]
  exact (congrArg Prod.fst (h.joint_read started z (h.phase z) hr)).symm

end CenteredPencil

#print axioms Lifted.row_smooth
#print axioms CenteredPencil.position_deriv
#print axioms CenteredPencil.terminal_matches
#print axioms CenteredPencil.terminal_position
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
