import Cylinder
import NativeRun
import TimePrefix
import PreSlab

/-!
# Physical solutions on the longitudinal cylinder

The finite cell supplies the coefficients, directions and periods.
The equations below hold at every longitudinal position. The time
interval in the definition of a solution can be chosen independently
of the times used by the finite cell.
-/
namespace Cusp.Reg
open Set Filter Frame Normal SimpleWave Strip StripNorm Entry Weights MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {s r h v c ν : ℝ} {U V : D → E} {x : D}

def Region.zeroOrder (aux : Region e t (Axes.origin e t) ax.L E k N L) :
    System e t aux.dir aux.C aux.B aux.F 0 0 :=
  { aux.sys with order := by decide }

def Region.Physical (aux : Region e t (Axes.origin e t) ax.L E k N L)
    (U : D → E) (x : D) : Prop :=
  U x ∈ aux.sys.W ∧ Solves e t aux.dir aux.C U x

structure Tube (ax : Axes e t a y θ l lo up R)
    (aux : Region e t (Axes.origin e t) ax.L E k N L)
    (s r : ℝ) (U : D → E) : Prop where
  smooth : ContDiff ℝ ∞ U
  per : ∀ i, Function.Periodic U (ax.period i)
  phys : ∀ x, θ x ∈ Icc s r → aux.Physical U x

structure Geometry (ax : Axes e t a y θ l lo up R)
    (aux : Region e t (Axes.origin e t) ax.L E k N L)
    (b : Symbols ι E) (A : E → E →L[ℝ] E) (ν : ℝ) : Prop where
  span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w
  law : aux.Compatible a y b A
  speed : aux.sys.Speed ax.k ν
  nonneg : 0 ≤ ν

omit [Fintype ι] in
theorem Tube.restrict (sol : Tube ax aux s r U) (sub : Icc h v ⊆ Icc s r) :
    Tube ax aux h v U :=
  ⟨sol.smooth,sol.per,fun x hx => sol.phys x (sub hx)⟩

end
end Cusp.Reg
