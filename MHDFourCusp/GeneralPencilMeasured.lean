import MHDFourCusp.GeneralPencilRead

/-!
# Measured contacts and their attached pressure charts
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Chart Eigen Axis db dy)
open CartesianEnergy (perturbedProblem asDatum)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
    {ε t₀ κ r c k A : ℝ} {a b : Strip.Point 2} {q q₀ : Chart} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}
open MHDFourCusp.Terminal.EntranceCell (Spectral)
open PressureRows (Args)
variable {U : State} {e : Eigen} {H L : ℝ}

open General (background)
open PressureRows (label)
open Cut (HighField)

/-- These quantities may be fixed before choosing the amplitude, the
member of the compact family and the perturbation. -/
structure PencilBounds where
  w : Budget
  U : State
  r : ℝ
  H : ℝ
  k : ℝ
  M : ℝ
  radius : 0 < r
  cost : 0 < H
  curve : 0 < k
  near : 0 ≤ M

/-- Data on a single smooth solution. The eigenvector is normalized
at the actual background. The derivative bound D can depend on the
amplitude and the background, and is shared by the approximations. -/
structure MeasuredPencil {P : Problem 2 State} (v : Development P) (i : Family)
    (d : PencilBounds) (e : Eigen) (β ε τ x : ℝ) (m : ℕ) (D : ℝ)
    (T : Angles → ℝ) (Y : Angles → Point) where
  q : Chart
  l : Strip.Point 2
  b : Strip.Point 2
  ρ : ℝ
  κ : ℝ
  c : ℝ
  A : ℝ
  lo : ℝ
  hi : ℝ
  positive : 0 < τ-ε^50
  width : 0 < ρ
  left : l 0 = -ρ
  right : b 0 = ρ
  bottom : ∀ j : Axis, l j.succ = 0
  top : ∀ j : Axis, b j.succ = 2*Real.pi
  src : Source v q (τ-ε^50) ε c d.k A l b
  branch : BranchBounds e d.U d.r d.H
  row : q.e = e.scaled ε
  entry : ∀ y : Icc l b, dist (q.args (atLabel (τ-ε^50) y)) (d.U,0) ≤ d.r/2
  close : ∀ y : Icc l b, dist (q.args (atLabel (τ-ε^50) y)) (background β,0) ≤ d.M*ε
  start : 0 < lo
  cap : hi ≤ 2*ε^50
  graph : ContactGraph v q (τ-ε^50) κ lo hi T Y
  angles : Coordinates ε τ x T Y
  pencil : CenteredPencil v q (τ-ε^50) i ε κ d.w l b T Y
  high : ∀ z, let t := pencil.trial z
    HighField l b t.q t.F ε t.T m D

def MeasuredPencil.lift {d : PencilBounds} {β τ x D : ℝ} {m : ℕ}
    (p : MeasuredPencil u i d e β ε τ x m D T Y) (press : S ⊆ Ω) :
    MeasuredPencil (ambient press ε u) i d e β ε τ x m D T Y := by
  have impact (z : Angles) :
      Impact (ambient press ε u) p.q z (τ-ε^50+T z) (Y z) := by
    obtain ⟨t,y,fr,absent,a,b,l,q,F,t',X,Z,R,A,G,v,row,pos,zero,eq,tr,tail⟩ := p.graph.touch z
    exact ⟨t,y,fr,absent,a,b,l,q,F,t',X,Z,R,A,G,v,row,pos,zero,eq,tr.ambient_trace press ε,tail⟩
  exact ⟨p.q,p.l,p.b,p.ρ,p.κ,p.c,p.A,p.lo,p.hi,p.positive,p.width,p.left,p.right,p.bottom,p.top,
    p.src.ambient_source press,p.branch,p.row,p.entry,p.close,p.start,p.cap,
    ⟨p.graph.bounds,p.graph.periodic,p.graph.slope,impact⟩,p.angles,p.pencil.ambient_pencil press,p.high⟩

theorem MeasuredPencil.period {P : Problem 2 State} {v : Development P}
    {d : PencilBounds} {β τ x D : ℝ} {m : ℕ}
    (p : MeasuredPencil v i d e β ε τ x m D T Y) (j : Axis) (z : Angles) :
    T (Terminal.turn j z) = T z ∧ label (Y (Terminal.turn j z)) = label (Y z) :=
  ⟨p.graph.periodic j z,p.angles.periodic j z⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.MeasuredPencil.period
