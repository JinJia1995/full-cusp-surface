import ArcPropagation
import MaximalInterval

/-!
# The ordinary Cauchy problem and its smooth restrictions

The local existence time depends on a compact subset of the state
domain and a spatial norm. A local solution has smooth representatives
on a closed interval. This input concerns a single Cauchy datum.
-/
namespace Cusp.Reg
open Set Filter Chain Frame Normal SimpleWave Strip StripNorm Entry Weights MeasureTheory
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

variable [Fintype κ] [DecidableEq κ]
  {Ω : Set E} {m : Measure (ℝ × Icc lo up)}
  {base field : D → E} {T : ℝ}

/-- Local well-posedness in the physical coordinates on the cylinder. -/
structure LocalTheory (ax : Axes e t a y θ l lo up R)
    (aux : Region e t (Axes.origin e t) ax.L E k N L) (b : Symbols ι E)
    (A : E → E →L[ℝ] E) (Ω : Set E) (m : Measure (ℝ × Icc lo up)) (base : D → E) : Prop where
  inside : Ω ⊆ aux.sys.W
  unique : ∀ s q r : ℝ, s ≤ q → s ≤ r → ∀ g : D → E, ∀ U V : D → E,
    CauchyStep e t a y b A ax.period Ω ax.cylinder s q (fun z => g (ax.cylinder s z)) U →
    CauchyStep e t a y b A ax.period Ω ax.cylinder s r (fun z => g (ax.cylinder s z)) V →
    ∀ x, θ x ∈ Icc s (min q r) → U x = V x
  solve : ∀ H : Set E, IsCompact H → H ⊆ Ω → ∀ M : ℝ, 0 ≤ M →
    ∃ τ : ℝ, 0 < τ ∧ ∀ s : ℝ, ∀ g : D → E, ContDiff ℝ ∞ g →
      (∀ i, Function.Periodic g (ax.period i)) →
      (∀ z, g (ax.cylinder s z) ∈ H) →
      Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) g base (ax.cylinder s z)) m →
      (∫ z, spatialDensity e t (2*sob (n+1)+1) g base (ax.cylinder s z) ∂m) ≤ M →
      ∃ V, Tube ax aux s (s+τ) V ∧
        (∀ z, V (ax.cylinder s z) = g (ax.cylinder s z)) ∧
        ∀ q ∈ Icc s (s+τ), ∀ z, V (ax.cylinder q z) ∈ Ω

omit [Fintype κ] [DecidableEq κ] in
theorem Tube.step (g : Tube ax aux s r V) (law : aux.Compatible a y b A)
    (trace : ∀ z, V (ax.cylinder s z) = U (ax.cylinder s z))
    (inside : ∀ q ∈ Icc s r, ∀ z, V (ax.cylinder q z) ∈ Ω) :
    CauchyStep e t a y b A ax.period Ω ax.cylinder s r (fun z => U (ax.cylinder s z)) V := by
  refine ⟨trace,g.per,?_⟩
  intro q hq z
  have hx := (ax.cylinder_coord q z).1
  exact ⟨inside q hq z,g.smooth.contDiffAt,
    (law.equation (g.phys _ (hx.symm ▸ hq)).2).self_of_nhds⟩

/-- The field has one maximal lifetime, with no value required at its endpoint. -/
structure Evolution (ax : Axes e t a y θ l lo up R)
    (aux : Region e t (Axes.origin e t) ax.L E k N L)
    (b : Symbols ι E) (A : E → E →L[ℝ] E) (Ω : Set E)
    (s T r : ℝ) (U field : D → E) : Prop where
  start : 0 < s
  positive : s < T
  last : T ≤ r
  maximal : ∀ q, Reachable e t a y b A ax.period Ω ax.cylinder s r U q → q ≤ T
  smooth : ∀ x, θ x ∈ Ioo 0 T → ContDiffAt ℝ ∞ field x
  per : ∀ i, Function.Periodic field (ax.period i)
  early : ∀ x, θ x ∈ Ioc 0 s → field x = U x
  seam : ∀ x, θ x = s → field =ᶠ[𝓝 x] U
  phys : ∀ x, θ x ∈ Ico s T → field x ∈ Ω ∧ aux.Physical field x

omit [Fintype κ] [DecidableEq κ] in
theorem Evolution.prefix (ev : Evolution ax aux b A Ω s T r U field)
    (v : Ico s T) :
    let F := prefixField θ (e t) s T field v
    Tube ax aux s v F ∧ (∀ z, F (ax.cylinder s z) = U (ax.cylinder s z)) ∧
    ∀ q ∈ Icc s (v:ℝ), ∀ z, F (ax.cylinder q z) ∈ Ω := by
  intro F
  have germ (x) (hx : θ x ∈ Icc s (v : ℝ)) : F =ᶠ[𝓝 x] field :=
    prefixField_germ θ (e t) s T field v ev.start hx
  have live (x) (hx : θ x ∈ Icc s (v : ℝ)) := ev.phys x ⟨hx.1,hx.2.trans_lt v.property.2⟩
  refine ⟨⟨prefixField_smooth ax.time ev.start ev.smooth v,
    fun i => prefixField_periodic (ax.common_period i).1 (ev.per i) v,?_⟩,?_,?_⟩
  · intro x hx
    exact (live x hx).2.congr (germ x hx)
  · intro z
    have time := (ax.cylinder_coord s z).1
    exact ((germ _ (by rw [time]; exact ⟨le_rfl,v.property.1⟩)).trans
      (ev.seam _ time)).eq_of_nhds
  · intro q hq z
    have time := (ax.cylinder_coord q z).1
    have hx : θ (ax.cylinder q z) ∈ Icc s (v : ℝ) := by rwa [time]
    rw [(germ _ hx).eq_of_nhds]
    exact (live _ hx).1

end
end Cusp.Reg
