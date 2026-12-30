import MHDFourCusp.TiltedJointPayment

/-!
# Continuity of the retained dissipation

Only the value of the minimum spacing occurs here. Its right
derivative was used in the signed estimate and has disappeared.
The division by J in the continuity argument is local to one
positive prefix and contributes no constant to the estimate.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box Flux event Graph Fields)
open PressureRows (Axis D)
open Recovery.Product (power)
open StripNorm (topWords)
open Divergence (dt)
open scoped ContDiff

variable (k : Cut)

def normalSquare (α : Word) (x : Point) :=
  let f := k.G.fields
  let p := k.F x
  let V := f.M p (k.G.Z (k.W α) p)
  f.A p V (Ring.inverse (f.lowerClockMatrix p (k.a x)) V)

def strength (x : Point) := k.g x * k.G.fields.m' (k.F x)

def rawMass (α : Word) (x : Point) := LowerMaterial.mass k.G (k.W α) k.t k.d₀ k.g x

def dissipation (m : ℝ → ℝ) (c₀ : ℝ) (x : Point) := k.retained (m (x none)) c₀ x

variable {k} {x : Point} {b : Box} {r ε M L c P A B K C : ℝ}
  {m : ℝ → ℝ} {c₀ : ℝ}

namespace Core
variable (h : k.Core x r ε M L c P A B K C)
include h

theorem smooth_F : ContDiffAt ℝ 1 k.F x := by
  have hg : ContDiffAt ℝ 1 k.g x := h.transport.diff.of_le (by decide)
  unfold F affineClock PressureRows.clockChange
  exact (contDiffAt_id.add ((k.t.contDiff.contDiffAt.mul (hg.sub contDiffAt_const)).smul
    contDiffAt_const)).add contDiffAt_const

theorem continuous_coeff :
    ContinuousAt k.strength x ∧ ContinuousAt k.compression x := by
  have hJ : ContDiffAt ℝ 1 (k.q.J ∘ k.F) x := h.transport.frame.J.comp x h.smooth_F
  have h₀ : ContinuousAt k.compression x :=
    (((hJ.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt).neg
  obtain ⟨_,_,_,_,_,_,_,_,hcut,_⟩ := h.parameters
  have hB : ContinuousAt (fun y => k.F y (some 0)) x :=
    (continuous_apply _).continuousAt.comp h.smooth_F.continuousAt
  have h' : ContinuousAt (fun y => deriv k.cut (k.F y (some 0))) x :=
    (hcut.smooth.continuous_deriv le_rfl).continuousAt.comp hB
  exact ⟨h.transport.diff.continuousAt.mul (continuousAt_const.mul h'),h₀⟩

theorem continuous_mass (α : Word) (ht : ContinuousAt (k.lowFlux α .t) x) :
    ContinuousAt (k.rawMass α) x := by
  have hJ : ContinuousAt (k.q.J ∘ k.F) x := (h.transport.frame.J.comp x h.smooth_F).continuousAt
  have hn : (k.q.J ∘ k.F) x ≠ 0 := (h.transport.weight.trans_le h.transport.spacing).ne'
  refine (ht.div hJ hn).congr ?_
  filter_upwards [hJ.eventually_ne hn] with y hy
  change k.lowFlux α .t y / (k.q.J ∘ k.F) y = k.rawMass α y
  rw [lowFlux, LowerMaterial.current_time]
  exact mul_div_cancel_left₀ _ hy

theorem continuous_normal (α : Word) (hw : Graph.ColumnC1 (k.W α) (k.F x)) :
    ContinuousAt (k.normalSquare α) x := by
  let F := k.F
  let f := k.G.fields
  let a := k.a
  let S := fun y => f.lowerSideMatrix (F y) (a y)
  let U := fun y => f.lowerClockMatrix (F y) (a y)
  let V := fun y => f.M (F y) (k.G.Z (k.W α) (F y))
  let d := h.transport
  have hF := h.smooth_F
  have ha (i : Axis) : ContDiffAt ℝ 1 (fun y => a y i) x := by
    unfold a Cut.a lowerClockSlope D
    exact k.t.contDiff.contDiffAt.mul
      ((d.diff.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)
  have hS : ContDiffAt ℝ 1 S x := by
    unfold S Fields.lowerSideMatrix
    exact ContDiffAt.sum fun i _ => (ha i).smul ((d.frame.D i).comp x hF)
  have hU : ContDiffAt ℝ 1 U x := contDiffAt_const.sub hS
  obtain ⟨u,hu⟩ := f.lowerClockMatrix_isUnit (F x) (a x) d.frame.state h.speed d.slope
  have he : (↑u : PressureEnergy.Mat) = U x := hu
  have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := (1 : WithTop ℕ∞)) u
  rw [he] at hi
  have hR : ContDiffAt ℝ 1 (Ring.inverse ∘ U) x := hi.comp x hU
  have hV : ContDiffAt ℝ 1 V x :=
    (d.frame.M.comp x hF).clm_apply ((d.frame.Z hw).comp x hF)
  exact (((d.frame.A.comp x hF).clm_apply hV).clm_apply (hR.clm_apply hV)).continuousAt

end Core

theorem event_none (s : ℝ) (z : PressureEnergy.Space) : event s z none = s := by
  simp [event, PressureEnergy.vec, Cartesian.e]

theorem dissipation_event (k : Cut) (m : ℝ → ℝ) (c₀ s : ℝ) (z : PressureEnergy.Space) :
    k.dissipation m c₀ (event s z) = k.retained (m s) c₀ (event s z) := by
  rw [dissipation,event_none]

private theorem prod {f g : Point → ℝ} (hf : b.Joint f) (hg : b.Joint g) :
    b.Joint (fun x => f x * g x) := ContinuousOn.mul hf hg

theorem Regular.dissipation_joint (h : k.Regular b) (hc : Time.Clock m b.start b.stop c₀)
    (hp : b.On (fun x => k.Core x (m (x none)) ε M L c P A B K C))
    (hw : b.On (fun x => ∀ α ∈ Hierarchy.lower k.N, Graph.ColumnC1 (k.W α) (k.F x))) :
    b.Joint (k.dissipation m c₀) := by
  let u := fun x : Point => m (x none)
  have hu : b.Joint u := by
    unfold Box.Joint u
    simp only [event_none]
    exact hc.cont.comp continuous_fst.continuousOn (fun _ h' => h'.1)
  have h₀ (p : ℝ × PressureEnergy.Space) (ht : p ∈ b.slab) :
      u (event p.1 p.2) ≠ 0 := by
    simp only [u,event_none]
    exact (hc.pos p.1 ht.1).ne'
  have hβ (a : ℝ) : b.Joint (fun x => u x ^ a) :=
    ContinuousOn.rpow_const hu (fun p ht => Or.inl (h₀ p ht))
  have hu' (a : ℝ) : b.Joint (fun x => a / u x) :=
    ContinuousOn.div continuousOn_const hu h₀
  have hd {I : Finset Word} {F : Word → Flux} (hr : ∀ α ∈ I, b.RegularFlux (F α)) :
      b.Joint (fun x => damping I F (u x) c₀ x) :=
    sum_joint fun α hα => prod ((hu' c₀).const_mul _) (prod (hβ _) ((hr α hα).joint .t))
  have ht : b.Joint (fun x => k.topDamping (u x) c₀ x) :=
    prod (hu' _) (sum_joint fun α hα => prod (hβ _) ((h.high α hα).joint .t))
  have ho : b.Joint (fun x => k.orderDamping (u x) c₀ x) :=
    ((hd h.low).add ht).add (hd h.aux)
  have hη : b.Joint k.strength :=
    Box.Joint.of_at fun s hs z hz => (hp s hs z hz).continuous_coeff.1
  have hρ : b.Joint k.compression :=
    Box.Joint.of_at fun s hs z hz => (hp s hs z hz).continuous_coeff.2
  have hq (α : Word) (hα : α ∈ Hierarchy.lower k.N) : b.Joint (k.normalSquare α) :=
    Box.Joint.of_at fun s hs z hz => (hp s hs z hz).continuous_normal α (hw s hs z hz α hα)
  have hr (α : Word) (hα : α ∈ Hierarchy.lower k.N) : b.Joint (k.rawMass α) :=
    Box.Joint.of_at fun s hs z hz => (hp s hs z hz).continuous_mass α
      ((h.low α hα).smooth s hs z hz .t).continuousAt
  have hw' (α : Word) : b.Joint (fun x => (u x ^ power α)^2) := ContinuousOn.pow (hβ _) _
  have hn : b.Joint (fun x => k.normalGain (u x) x) :=
    prod hη (sum_joint fun α hα => prod (hw' α) (hq α hα))
  have hs : b.Joint (fun x => k.spacingGain (u x) x) :=
    prod hρ (sum_joint fun α hα => prod (hw' α) (hr α hα))
  exact ContinuousOn.add (ContinuousOn.div_const ho 2) (ContinuousOn.div_const (hn.add hs) 8)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Regular.dissipation_joint
