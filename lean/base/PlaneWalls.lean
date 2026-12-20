import PlaneCorridor
import WallArc
import CoreWalls

/-!
# Wall estimates from a plane wave on a label interval

The comparison field is prescribed along the trajectories of the
reference wave. A bound on the spacing there gives the lower bound
for the physical slope. The two label margins pass to the endpoints
of the physical interval by the exact label identity.
-/
namespace Cusp.Reg
open Set Frame Normal SimpleWave Strip
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [Fintype ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n j N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {B : ℝ} {k : Fin (n+1)} {R : Region e t o L E j N B}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)}

structure ArcData (ref : Reference b f w x₀ K) (P : MovingRegion R k)
    (U V W : D → E) (s : ℝ) (a : κ) (l : D →L[ℝ] ℝ) (x : D) (lo hi : ℝ) : Prop where
  trace : ∀ u ∈ Icc lo hi, V (x + (ref.track s u-l x) • e a) = f (ref.ξ u)
  cover : ∀ p ∈ Icc (ref.track s lo) (ref.track s hi),
    ∃ z ∈ Icc (P.d.left s) (P.d.right s), ∃ Δ : D,
      o s + L z + Δ = x + (p-l x) • e a ∧ Function.Periodic U Δ ∧ Function.Periodic V Δ
  related : ∀ p ∈ Icc (ref.track s lo) (ref.track s hi),
    Related κ n W U (x + (p-l x) • e a)

variable {ref : Reference b f w x₀ K} {P : MovingRegion R k}
  {U V W : D → E} {s : ℝ} {a : κ} {l : D →L[ℝ] ℝ} {x : D} {lo hi α β : ℝ}

theorem ArcData.wall (arc : ArcData ref P U V W s a l x lo hi)
    (wave : Datum b A f w x₀) (lt : lo < hi)
    (inside : ∀ u ∈ Icc lo hi, |u| < 2*ref.r)
    (time : |s-Plane.T w x₀| < 2*ref.r)
    (pos : ∀ u ∈ Icc lo hi, 0 < deriv (ref.track s) u)
    (smoothV : ContDiff ℝ ∞ V) (smoothW : ContDiff ℝ ∞ W)
    (lower : lo ≤ α-ref.r/2) (upper : β+ref.r/2 ≤ hi) :
    WallData P U V s a l b (f x₀) x (ref.track s lo) (ref.track s hi) W α β 1 (ref.r/2) := by
  obtain ⟨order,slope,left,right⟩ :=
    ref.wall_arc wave lt inside time pos e a l x V smoothV arc.trace
  exact ⟨order,arc.cover,slope,left.le.trans lower,upper.trans right.ge,arc.related,smoothW⟩

end Cusp.Reg
