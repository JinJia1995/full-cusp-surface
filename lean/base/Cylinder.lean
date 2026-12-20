import Relabel
import ReferenceSlabs
import BranchRestart

/-!
# Physical slices with periodic transverse coordinates

The real coordinate gives the physical longitudinal position. The
remaining coordinates are read from the compact cell. We use a common
period for a pair of fields so that both may be compared at the same
representative. Smoothness and the differential equation then extend
from the representatives to every point on the time slice.
-/
namespace Cusp.SimpleWave.Axes
open Set Strip
noncomputable section

variable {ι : Type} {κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ} (ax : Axes e t a y θ l lo up R)

def cylinder (s : ℝ) (z : ℝ × Icc lo up) := ax.labelLine s z.2 z.1

theorem cylinder_coord (s : ℝ) (z : ℝ × Icc lo up) :
    θ (ax.cylinder s z) = s ∧ l (ax.cylinder s z) = z.1 :=
  ax.labelLine_coord s z.2 z.1

theorem cylinder_continuous : Continuous (Function.uncurry ax.cylinder) :=
  ax.representative_continuous.comp
    ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

theorem cylinder_pair (span : ∀ x, ∃ w, x = origin e t (θ x) + ax.L w)
    {u v : D → E} (pu : ∀ i, Function.Periodic u (ax.period i))
    (pv : ∀ i, Function.Periodic v (ax.period i)) (x : D) :
    ∃ z Δ, x = ax.cylinder (θ x) z + Δ ∧ Function.Periodic u Δ ∧ Function.Periodic v Δ := by
  have pair : ∀ i, Function.Periodic (fun p => (u p,v p)) (ax.period i) :=
    fun i p => Prod.ext (pu i p) (pv i p)
  obtain ⟨z,Δ,eq,_,_,per⟩ := ax.representative_exists _ span pair x
  exact ⟨(l x,z),Δ,eq,fun p => congrArg Prod.fst (per p),fun p => congrArg Prod.snd (per p)⟩

end
end Cusp.SimpleWave.Axes

namespace Cusp.StripNorm
open Set Chain SimpleWave Strip
open scoped ContDiff

variable {κ ι E : Type} {D : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R s r : ℝ} {ax : Axes e t a y θ l lo up R}
  {b : Normal.Symbols ι E} {A : E → E →L[ℝ] E} {domain : Set E}
  {data : ℝ × Icc lo up → E} {U : D → E}

theorem CauchyStep.full (sol : CauchyStep e t a y b A ax.period domain ax.cylinder s r data U)
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (x : D) (hx : θ x ∈ Icc s r) :
    U x ∈ domain ∧ ContDiffAt ℝ ∞ U x ∧
      mixed e [t] U x + A (U x) (mixed e [a] U x) +
        (∑ i, b.D i (U x) (mixed e [y i] U x)) = 0 := by
  obtain ⟨z,Δ,loc,per,_⟩ := ax.cylinder_pair span sol.2.1 sol.2.1 x
  obtain ⟨inside,smooth,eqn⟩ := sol.2.2 (θ x) hx z
  have back : ContDiffAt ℝ ∞ U (x - Δ) := by
    rw [loc,add_sub_cancel_right]
    exact smooth
  have here : ContDiffAt ℝ ∞ U x := by
    have shift : ContDiffAt ℝ ∞ (fun p : D => p - Δ) x := contDiffAt_id.sub contDiffAt_const
    have fixed : U ∘ (fun p => p - Δ) = U := funext per.sub_eq
    exact fixed ▸ back.comp x shift
  refine ⟨?_,here,?_⟩
  · rw [loc,per _]
    exact inside
  · rw [loc]
    simpa only [per _,Reg.level_periodic_word per] using eqn

end Cusp.StripNorm
