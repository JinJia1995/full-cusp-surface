import ConeStrip
import PlaneCell

/-!
# Reversal of the time direction

We keep the physical field and the spatial chart fixed. Reversing the
time direction and negating each spatial coefficient multiplies the
equation by -1. The quadratic energy and the absolute flux are unchanged.
-/
namespace Cusp.Reg
open Chain LocalEnergy Filter
noncomputable section

def flipDir {κ D : Type*} [DecidableEq κ] [Neg D] (e : κ → D) (t i : κ) : D :=
  if i = t then -e i else e i

namespace System
variable {D : Type*} {κ E : Type} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {e : κ → D} {t : κ} {σ : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}

def reverse (sys : System e t σ C B F 0 0) :
    System (flipDir e t) t σ (-C) B (-F) 0 0 := by
  refine ⟨sys.W,sys.compact,sys.order,sys.spatial,sys.L,sys.nonneg,sys.lower,sys.upper,
    sys.pos,sys.up,fun j w hw => (sys.hC j w hw).neg,sys.hB,
    fun j w hw => (sys.hF j w hw).neg,sys.sym,?_,?_,sys.metric⟩
  · intro j w hw p q
    exact congrArg Neg.neg (sys.symF j w hw p q)
  · intro j w hw p q
    change -(F j w p q) = B w p (-(C j w q))
    rw [map_neg,sys.fact j w hw]

omit [NormedSpace ℝ D] in
theorem reverse_speed (sys : System e t σ C B F 0 0) {k : Fin (n+1)} {ν : ℝ}
    (h : sys.Speed k ν) : sys.reverse.Speed k ν := by
  intro w hw p
  change |-(F k w p p)| ≤ ν * B w p p
  rw [abs_neg]
  exact h w hw p

theorem reverse_solves (sys : System e t σ C B F 0 0) {u : D → E} {x : D}
    (sol : Solves e t σ C u x) : Solves (flipDir e t) t σ (-C) u x := by
  filter_upwards [sol] with z hz
  have ht : directional (flipDir e t) t u z = -directional e t u z := by
    simp [directional,flipDir]
  have hs (j) : directional (flipDir e t) (σ j) u z = directional e (σ j) u z := by
    simp [directional,flipDir,sys.spatial j]
  simp only [ht,hs,Pi.neg_apply,ContinuousLinearMap.neg_apply,Finset.sum_neg_distrib,
    ← neg_add,hz,neg_zero]

end System
end
end Cusp.Reg

namespace Cusp.SimpleWave.Axes
open Strip Reg
noncomputable section

variable {ι : Type} {κ D : Type*} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ}

def reverse (ax : Axes e t a y θ l lo up R) :
    Axes (flipDir e t) t a y (-θ) l lo up R := by
  refine ⟨ax.k,ax.j,ax.L,?_,?_,?_,ax.read,?_,?_,ax.distinct,ax.full,ax.dirs,ax.left,
    ax.right,ax.width,ax.positive,ax.narrow,ax.fits⟩
  · simp [flipDir,ax.time]
  · simp [flipDir,ax.fixed]
  · intro z
    simp [ax.horizontal]
  · simp [flipDir,ax.spatial.1,ax.normal]
  · intro i
    simp [flipDir,ax.spatial.2 i,ax.transverse]

theorem reverse_period (ax : Axes e t a y θ l lo up R) (i : ι) :
    ax.reverse.period i = ax.period i := rfl

theorem reverse_columns (ax : Axes e t a y θ l lo up R) {σ : Fin (n+1) → κ}
    (columns : ∀ j, ax.L (Pi.single j 1) = e (σ j)) :
    ∀ j, ax.reverse.L (Pi.single j 1) = flipDir e t (σ j) := by
  intro j
  have ne : σ j ≠ t := by
    intro h
    have eq := ax.horizontal (Pi.single j 1)
    rw [columns,h,ax.time] at eq
    exact one_ne_zero eq
  rw [flipDir,if_neg ne]
  exact columns j

theorem reverse_span (ax : Axes e t a y θ l lo up R)
    (span : ∀ x, ∃ w, x = origin e t (θ x) + ax.L w) :
    ∀ x, ∃ w, x = origin (flipDir e t) t ((-θ) x) + ax.reverse.L w := by
  intro x
  obtain ⟨w,hw⟩ := span x
  refine ⟨w,?_⟩
  change x = ((-θ) x) • flipDir e t t + ax.L w
  simpa [origin,flipDir] using hw

end
end Cusp.SimpleWave.Axes
