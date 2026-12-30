import MHDFourCusp.TiltedJointSmooth

/-!
# The two periodic directions

Matching is needed only for the two transverse flux components. All
periodic data in the statement are the original chart and lapse. The
normal multiplier does not appear in these two components.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureEnergy (Dir Col Flux Graph Box coeff)
open PressureRows (Chart Frame Axis D dy)
open LowerMaterial (rho)
open scoped ContDiff

structure Periodic (k : Cut) (b : Box) : Prop where
  time : ∀ i, k.t (b.shift i) = 0
  lapse : ∀ i, Function.Periodic k.g (b.shift i)
  graph : ∀ i, Function.Periodic k.q.Φ (b.shift i)
  ambient : ∀ i, Function.Periodic k.q.u (b.shift i)

private def lowSide (q : PressureRows.Frame) (w : Col) (a : Axis → ℝ) (l : ℝ) (i : Axis) :=
  let c := coeff q
  let A := metric q.U
  let V := c.Z w
  let U := fun j => LowerMaterial.rho c a • c.Y w j - (a j • c.P) V
  let Y := TransportFlux.square c w A
  let v := -(q.J*q.d i)
  l * (q.J*A (q.D i V) V + v*Y) + l*v*((∑ j, A (U j) (U j))-Y)

variable {k : Cut} {b : Box}
namespace Periodic
variable (h : k.Periodic b)
include h

theorem translated (i : Axis) (x : Point) :
    k.F (x + b.shift i) = k.F x + b.shift i := by
  simp only [F,affineClock,PressureRows.clockChange,map_add,h.time i,add_zero,h.lapse i x]
  abel

theorem angle (i : Axis) : Function.Periodic k.a (b.shift i) := by
  intro x
  funext j
  have hd : fderiv ℝ k.g (x+b.shift i) = fderiv ℝ k.g x := by
    rw [← fderiv_comp_add_right (b.shift i),funext (h.lapse i)]
  simp only [a,lowerClockSlope,D,map_add,h.time i,add_zero,hd]

theorem frame (i : Axis) : Function.Periodic k.q.frame (b.shift i) :=
  fun x => congrArg k.q.e.frame (chart_data_periodic k.q b i (h.graph i) (h.ambient i) x)

theorem word (i : Axis) (α : Word) : Function.Periodic (k.W α) (b.shift i) :=
  entranceWordColumn_periodic k.q k.t k.d₀ k.g α _ (h.time i) (h.lapse i)
    (fun x => congrArg pack (chart_data_periodic k.q b i (h.graph i) (h.ambient i) x))

theorem low (α : Word) (i : Axis) : Function.Periodic (k.lowFlux α (.y i)) (b.shift i) := by
  intro x
  let V := fun y => lowSide (k.q.frame (k.F y)) (k.W α (k.F y)) (k.a y) (k.g y) i
  change V (x+b.shift i) = V x
  unfold V
  rw [h.translated,h.frame i,h.word i α,h.angle i,h.lapse i]

theorem aux (α : Word) (i : Axis) : Function.Periodic (k.auxFlux α (.y i)) (b.shift i) := by
  intro x
  let V := fun y => k.g y * GeoFlux.flux (coeff (k.q.frame (k.F y)))
    (metric (k.q.frame (k.F y)).U) (k.W α (k.F y)) (.y i)
  change V (x+b.shift i) = V x
  unfold V
  rw [h.translated,h.frame i,h.word i α,h.lapse i]

/-- Differentiating the fluxes precedes the energy bootstrap. No
transport, compression, weighted jet or minimum estimate is needed. -/
theorem regular_of_point {ε M L : ℝ} (hp : b.On (k.AtPoint ε M L))
    (hg : b.On k.Germs) (hf : b.On (fun x => k.G.FrameC1 (k.F x))) : k.Regular b := by
  constructor
  · intro α _
    exact ⟨fun u hu z hz => (hp u hu z hz).low_C1 (hg u hu z hz) (hf u hu z hz) α,h.low α⟩
  · intro α _
    refine entranceWordCurrent_regular k.q k.t k.d₀ k.g α b
      (fun u hu z hz => (hg u hu z hz).lapse.of_le
        (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)) ?_ h.time h.lapse h.graph h.ambient
    intro u hu z hz
    have h₀ := hp u hu z hz
    have h₁ := hg u hu z hz
    exact columnCurrent_C1 k.q (k.W α) _ h₁.smooth (h₀.column h₁ α)
  · intro α _
    exact ⟨fun u hu z hz => (hp u hu z hz).aux_C1 (hg u hu z hz) α,h.aux α⟩

theorem regular {m : ℝ → ℝ} {ε M L c P A B K C : ℝ}
    (hp : b.On (fun x => k.Core x (m (x none)) ε M L c P A B K C))
    (hg : b.On k.Germs) : k.Regular b :=
  h.regular_of_point (ε := ε) (M := M) (L := L)
    (fun u hu z hz => (hp u hu z hz).point) hg
    (fun u hu z hz => (hp u hu z hz).transport.frame)

end Periodic
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Periodic.regular
