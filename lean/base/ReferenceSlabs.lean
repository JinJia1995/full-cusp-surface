import TrackBox
import TrackTrace

/-!
# Reference traces on the two comparison intervals

Three tests of the moving faces suffice for coverage. The first places
the entrance interval in the first cell. The other two keep the whole
corridor in the second cell by affine interpolation. Strict increase on
each outer label interval then gives coverage of the two physical arcs.
The agreement of the perturbed fields is recorded separately.
-/
namespace Cusp
open Set Frame Normal SimpleWave Strip FromGraph

variable {D : Type*} {ι κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)} {ref : Reference b f w x₀ K}
  {ax : Axes e t a y θ l lo up ref.r}

namespace Reg
variable [Fintype ι]

structure ReferenceSlabs (ref : Reference b f w x₀ K)
    (ax : Axes e t a y θ l lo up ref.r) (A : E → E →L[ℝ] E)
    {pre aux : Region e t (Axes.origin e t) ax.L E k N L}
    (first : MovingRegion pre ax.k) (second : MovingRegion aux ax.k)
    (v₁ v₂ : D → E) (τ : ℝ) : Prop where
  preLaw : pre.Compatible a y b A
  auxLaw : aux.Compatible a y b A
  stop : Plane.T w x₀+τ ≤ aux.stop
  entrance : BoxContains ax first (Plane.T w x₀-τ)
    (ref.corridor.m (Plane.T w x₀-τ)) (ref.corridor.M (Plane.T w x₀-τ))
  start : BoxContains ax second (Plane.T w x₀-τ)
    (ref.corridor.m (Plane.T w x₀-τ)) (ref.corridor.M (Plane.T w x₀-τ))
  finish : BoxContains ax second (Plane.T w x₀+τ)
    (ref.corridor.m (Plane.T w x₀+τ)) (ref.corridor.M (Plane.T w x₀+τ))
  initial : ref.TrackTrace θ l v₁ (Plane.T w x₀-τ) (-(3*ref.r/2)) (3*ref.r/2)
  left : ∀ s ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ),
    ref.TrackTrace θ l v₂ s (-(3*ref.r/2)) (-(ref.r/4))
  right : ∀ s ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ),
    ref.TrackTrace θ l v₂ s (ref.r/4) (3*ref.r/2)

structure ArcAgreement (ref : Reference b f w x₀ K)
    (ax : Axes e t a y θ l lo up ref.r) (u₁ u₂ F : D → E) (τ v : ℝ) : Prop where
  initial : ∀ z, ∀ p ∈ Icc (ref.corridor.m (Plane.T w x₀-τ)) (ref.corridor.M (Plane.T w x₀-τ)),
    Related κ n F u₁ (ax.labelLine (Plane.T w x₀-τ) z p)
  left : ∀ s ∈ Icc (Plane.T w x₀-τ) v, ∀ z, ∀ p ∈ Icc (ref.corridor.m s) (ref.corridor.left s),
    Related κ n F u₂ (ax.labelLine s z p)
  right : ∀ s ∈ Icc (Plane.T w x₀-τ) v, ∀ z, ∀ p ∈ Icc (ref.corridor.right s) (ref.corridor.M s),
    Related κ n F u₂ (ax.labelLine s z p)

variable {pre aux : Region e t (Axes.origin e t) ax.L E k N L}
  {first : MovingRegion pre ax.k} {second : MovingRegion aux ax.k}
  {v₁ v₂ : D → E} {τ : ℝ}

theorem ReferenceSlabs.boxes (h : ReferenceSlabs ref ax A first second v₁ v₂ τ)
    (wave : Datum b A f w x₀) (s : ℝ) (hs : s ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ))
    (middle : ref.corridor.left s ≤ ref.corridor.right s)
    (hl : ∀ u ∈ Icc (-(3*ref.r/2)) (-(ref.r/4)), 0 < deriv (ref.track s) u)
    (hr : ∀ u ∈ Icc (ref.r/4) (3*ref.r/2), 0 < deriv (ref.track s) u) :
    BoxContains ax second s (ref.corridor.m s) (ref.corridor.left s) ∧
      BoxContains ax second s (ref.corridor.right s) (ref.corridor.M s) := by
  have whole := BoxContains.interpolate (ref := ref) (a₁ := -(3*ref.r/2)) (a₂ := 3*ref.r/2)
    h.start h.finish hs
  have ordered (i j : ℝ) (lt : i < j) (pos : ∀ u ∈ Icc i j, 0 < deriv (ref.track s) u) :
      ref.track s i ≤ ref.track s j :=
    (branch_strict (fun u _ => (ref.track_deriv wave s u).differentiableAt.hasDerivAt)
      pos (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) lt).le
  have left : ref.corridor.m s ≤ ref.corridor.left s :=
    ordered _ _ (by linarith only [ref.width]) hl
  have right : ref.corridor.right s ≤ ref.corridor.M s :=
    ordered _ _ (by linarith only [ref.width]) hr
  exact ⟨⟨whole.1,middle.trans (right.trans whole.2.1),whole.2.2⟩,
    ⟨whole.1.trans (left.trans middle),whole.2.1,whole.2.2⟩⟩

end Reg

namespace SimpleWave.Reference.TrackTrace
open Reg

variable {R : Region e t (Axes.origin e t) ax.L E k N L} {P : MovingRegion R ax.k}
  {U V F : D → E} {s α β : ℝ}

theorem arcData (trace : ref.TrackTrace θ l V s α β)
    (box : BoxContains ax P s (ref.track s α) (ref.track s β)) (z : Icc lo up)
    (related : ∀ p ∈ Icc (ref.track s α) (ref.track s β), Related κ n F U (ax.labelLine s z p)) :
    ArcData ref P U V F s a l (ax.point s z) α β := by
  refine ⟨trace.line ax z,?_,related⟩
  intro p hp
  obtain ⟨u,hu,eq⟩ := box.cover z p hp
  exact ⟨u,hu,0,(add_zero _).trans eq,fun x => congrArg U (add_zero x),
    fun x => congrArg V (add_zero x)⟩

end SimpleWave.Reference.TrackTrace
end Cusp
