import SliceEquation
import EntryEquationGerm
import SpectralLaw
import FiberJet

/-!
# The physical equation near every root on a closed prefix

On the entrance slice, strict increase on the whole fiber identifies
the root with the point of the entrance chart. At every later time,
the physical slice contains a representative of each point up to a
transverse period. The equation then holds near the root independently
of the sign of the label derivative there.
-/
namespace Cusp.StripNorm
open Set Filter Frame SimpleWave Strip MeasureTheory
open scoped ContDiff Topology

variable {κ ι E : Type} {D I Z : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {d n n₀ k N : ℕ} {lo up : Point n₀} {R t₀ T Tmax : ℝ}
  {ax : Axes e t a y θ l lo up R} {F : Ico t₀ (min T Tmax) → D → E}
  {K : Set (Q ι E)} {μ : Measure Z} {initial U : D → E}
  {x : I → D} {u₀ v₀ : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}
  {w : Entry.RegularPair e t a y b l A U₀ x k N u₀ v₀ Φ Ψ P Q₀}
  {pre : Reg.Region e t (Axes.origin e t) ax.L E k N w.L}
  {first : Reg.MovingRegion pre ax.k} {u₁ v₁ : D → E}
  {r : D → Q ι E} {ψ : D → ℝ} {C : Corridor}

theorem NativeRun.root_equation
    (run : NativeRun e t a y b A ax.period t₀ (min T Tmax) Tmax F d K μ n initial U)
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (slices : ∀ s ∈ Ioo t₀ (min T Tmax), ∀ z p, ∃ u, run.slices s u = ax.labelLine s z p)
    (gluing : ∀ v j : Ico t₀ (min T Tmax), (j : ℝ) ≤ v →
      ∀ x, θ x = (j : ℝ) → F v =ᶠ[𝓝 x] F j)
    (v : Ico t₀ (min T Tmax)) (smooth : ContDiff ℝ ∞ (F v))
    (edge : BoundaryControl ax b U₀ C (F v) t₀ v)
    (entry : Reg.PhysicalMatch w first u₁ v₁ ax.point t₀ univ r ψ (F v) (C.m t₀) (C.M t₀)) :
    RootEquation ax b A U₀ C (F v) t₀ v := by
  have reps (j : Ico t₀ (min T Tmax)) (p : D) (ht : θ p ∈ Ioo t₀ (min T Tmax)) :
      ∃ u Δ, p = run.slices (θ p) u + Δ ∧ Function.Periodic (F j) Δ := by
    obtain ⟨z,Δ,loc,_,_,per⟩ := ax.representative_exists (F j) span (run.solution j).2.1 p
    obtain ⟨u,hu⟩ := slices (θ p) ht z (l p)
    refine ⟨u,Δ,?_,per⟩
    rw [hu]
    exact loc
  intro s hs z p point hp eq
  rcases hs.1.eq_or_lt with h | h
  · subst s
    exact entry.equation smooth z (mem_univ z) p hp eq (edge.initial z)
  · have time : θ (ax.labelLine s z p) ∈ Ioc t₀ (v : ℝ) := by
      rw [(ax.labelLine_coord s z p).1]
      exact ⟨h,hs.2⟩
    exact run.slice_equation_of_germs gluing reps v _ time

end Cusp.StripNorm
