import CoreGain
import NativeRun
import LevelFamily

/-!
# Compatibility and coverage on the physical corridor

Moving along a fiber preserves time. Thus agreement of the physical
solutions on an earlier slice gives agreement of their labels on every
fiber of that slice. To cover the center, we invert the label at each
of the physical positions between the two inner boundaries.
-/
namespace Cusp.StripNorm
open Set Frame Chain FromGraph Normal SimpleWave Strip MeasureTheory
open scoped ContDiff
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ T Tmax R : ℝ} {n : ℕ} {lo up : Point n}
  {ax : Axes e t a y θ l lo up R} {C : Corridor}
  {W : Ico t₀ (min T Tmax) → D → E}
  {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}

theorem corridor_same
    (align : ∀ v, OnCorridor C (W v) (h v))
    (past : ∀ v w : Ico t₀ (min T Tmax), (w : ℝ) ≤ v → ∀ x, θ x = (w : ℝ) → W v x = W w x) :
    SameFibers h := by
  intro v w hw z
  obtain ⟨uv,lv,rv⟩ := align v
  obtain ⟨uw,lw,rw'⟩ := align w
  refine ⟨congrFun (lv.trans lw.symm) _,congrFun (rv.trans rw'.symm) _,?_⟩
  intro p _
  have ht : θ (ax.point w z + (p-l (ax.point w z)) • e a) = (w : ℝ) := by
    rw [map_add,map_smul,ax.frame.1,smul_zero,add_zero,(ax.at_point w z).1]
  rw [uv,uw]
  exact congrArg (fun q : E => b.ℓ (q-U₀)) (past v w hw _ ht)

variable [Fintype κ] [DecidableEq κ] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
  {d n₀ : ℕ} {initial U : D → E} {K : Set (Q ι E)}

def NativeRun.fromCorridor
    (run : NativeRun e t a y b A ax.period t₀ (min T Tmax) Tmax W d K μ n₀ initial U)
    (law : ∀ v : Ico t₀ (min T Tmax), CoreLaw ax b S r A U₀ C (W v) t₀ v)
    (edge : ∀ v : Ico t₀ (min T Tmax), BoundaryControl ax b U₀ C (W v) t₀ v)
    (pos : ∀ v : Ico t₀ (min T Tmax), Increasing ax b C (W v) t₀ v)
    (align : ∀ v, OnCorridor C (W v) (h v))
    (past : ∀ v w : Ico t₀ (min T Tmax), (w : ℝ) ≤ v → ∀ x, θ x = (w : ℝ) → W v x = W w x)
    (read : ∀ v z, θ (run.Y v z) = (v : ℝ))
    (cover : ∀ v, ∀ z ∈ run.center v, ∃ z' p, p ∈ Icc (C.left v) (C.right v) ∧
      ax.point v z' + (p-l (ax.point v z')) • e a = run.Y v z)
    (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax)
    (ok : ∀ v, Realizes (h v) (g v)) :
    PhysicalRun g d K μ n₀ initial U := by
  refine run.toRun g (fun v => (ok v).physical.trans (align v).1) (fun v => (law v).smooth)
    (fun v w hw z => past v w hw _ (read w z)) ?_
  intro v z hz
  obtain ⟨z',p,hp,eq⟩ := cover v z hz
  have hs : (v : ℝ) ∈ Icc t₀ (v : ℝ) := ⟨v.property.1,le_rfl⟩
  obtain ⟨w,hg,_⟩ := (edge v).identify (law v).smooth (pos v) hs (align v) (ok v) z' p hp
  exact ⟨w,hg.trans eq⟩

end
end Cusp.StripNorm
