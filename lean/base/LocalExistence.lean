import ClassicalSlab
import CauchyLift
import ZerothUniqueness

/-!
# Smooth local existence and uniqueness on compact state sets

We use local existence with a uniform lifespan and a bound on the spatial
norm. The solutions being compared need only take values in the interior
of a fixed compact subset of the state domain. This gives a single speed
bound on the whole cylinder. Bounds for their derivatives are obtained
separately on each compact spatial cell.
-/
namespace Cusp.Cartesian
open Set StripNorm
open scoped ContDiff

variable {n : ℕ} {R : ℝ} {E : Type} [NormedAddCommGroup E]

section Existence
variable [NormedSpace ℝ E]

/-- Uniform local existence for smooth periodic Cauchy data. -/
def localExistence (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E) (Ω : Set E) (f : ℝ → E) : Prop :=
  let ax := axes hr period hp
  let m := cylinderVolume hr period hp
  let base := f ∘ longitudinal n
  ∀ G H : Set E, IsOpen G → G ⊆ Ω → IsCompact H → H ⊆ G → ∀ C : ℝ, 0 ≤ C →
    ∃ r : ℝ, 0 < r ∧ ∃ J : Set E, IsCompact J ∧ J ⊆ G ∧ ∃ B : ℝ,
      ∀ s : ℝ, ∀ g : Space n → E, ContDiff ℝ ∞ g → (∀ i, Function.Periodic g (ax.period i)) →
      SliceBound ax m base H g s C → ∃ U, Reg.RegularStep ax (directions D) A m base J s r B g U

variable {period : Fin n → ℝ} {hr : 0 < R} {hp : ∀ i, 0 < period i}
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E} {Ω : Set E} {f : ℝ → E}

theorem localTheory.existence (lc : localTheory hr period hp A D Ω f) :
    localExistence hr period hp A D Ω f := lc.solve

theorem step_slab {s b q : ℝ} {g U : Space n → E} {X : Set E}
    (step : CauchyStep e none (some 0) (fun i : Fin n => some i.succ) (directions D) A
      (axes hr period hp).period (interior X) (axes hr period hp).cylinder s q
      (fun z => g ((axes hr period hp).cylinder s z)) U) (hb : b ≤ q) :
    ClassicalSlab period A D X s b U := by
  have here (x : Space n) (hx : time n x ∈ Icc s b) :=
    lift_step hr hp step x ⟨hx.1,hx.2.trans hb⟩
  refine ⟨fun i => ?_, fun x hx => interior_subset (here x hx).1,
    fun x hx => (here x hx).2.1.continuousAt.continuousWithinAt,
    fun x hx => (here x ⟨hx.1.le,hx.2⟩).2, ?_⟩
  · rw [← axes_period hr period hp i]
    exact step.2.1 i
  · intro a _
    obtain ⟨L,hL,bound⟩ := slab_gradient_bound period a s b U (fun x hx => (here x hx).2.1)
    exact ⟨L,hL,fun t ht z hz j => bound t ⟨ht.1.le,ht.2⟩ z hz (some j)⟩

end Existence

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {period : Fin n → ℝ} {hr : 0 < R} {hp : ∀ i, 0 < period i}
  {A : E → E →L[ℝ] E} {p : Normal.Symbols (Fin n) E} {B : E → LocalEnergy.Form E}
  {Ω : Set E} {f : ℝ → E}

/-- Restrict the state domain before comparing solutions. The existence
clause applies to any open subset of the smaller domain. -/
theorem localExistence.compact_theory (lc : localExistence hr period hp A p.D Ω f)
    (sys : Branch.Symmetric A p.D B Ω) (X : Set E) (compact : IsCompact X) (safe : X ⊆ Ω) :
    Reg.CauchyTheory (axes hr period hp) p A (interior X) (cylinderVolume hr period hp)
      (f ∘ longitudinal n) := by
  constructor
  · intro s q r _ _ g U V first second
    have u := step_slab (hr := hr) (hp := hp) (A := A) (D := p.D) (g := g)
      (X := X) first (min_le_left q r)
    have v := step_slab (hr := hr) (hp := hp) (A := A) (D := p.D) (g := g)
      (X := X) second (min_le_right q r)
    exact slab_unique hr hp sys compact safe u v
      (lift_trace hr hp (A := A) (D := p.D) (g := g) first second)
  · intro G H ho sub hH inside C hC
    obtain ⟨r,hr',J,hJ,hJG,M,solve⟩ :=
      lc G H ho (sub.trans (interior_subset.trans safe)) hH inside C hC
    refine ⟨r,hr',J,hJ,hJG,M,?_⟩
    intro s g smooth per bound
    obtain ⟨U,step⟩ := solve s g smooth per bound
    exact ⟨U,step.smooth,step.per,step.trace,step.equation,step.bounded,step.energy⟩

end Cusp.Cartesian
