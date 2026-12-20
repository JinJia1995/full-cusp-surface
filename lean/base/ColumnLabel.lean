import ChartData
import Germ

/-!
# The fixed label on every state column

The labelling functional is constant in the chart. The transverse
directions therefore give zero when applied to the label equation.
Together with the longitudinal constraint this places V and every Wᵢ
in the same kernel locally. Fixed linear maps commute with each mixed
derivative, so the assertion extends to every word of the perturbation.
-/

namespace Cusp.FromGraph.ChartData

open Filter Frame Normal Chain
open scoped ContDiff Topology

variable {ι κ D E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {u v : D → Q ι E} {x : D} {Φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {r : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  (h : ChartData e t a y b u v Φ l r A U₀ x)

include h

/-- Differentiate the label along a transverse coordinate line and
insert the corresponding derivative of the state potential. -/
theorem fixed_transverse (hu : ContDiff ℝ ∞ u) (i : ι) :
    ∀ᶠ z in 𝓝 x, b.ℓ ((u z).2.2.2 i) = 0 := by
  have he : (b.ℓ ∘ fun z => (u z).1 - U₀) =ᶠ[𝓝 x] l := h.label
  filter_upwards [he.eventuallyEq_nhds, h.state_y i] with z hz hy
  have hd := ((contDiff_infty_iff_fderiv.mp hu).1 z).hasFDerivAt.fst
  have eq := ((b.ℓ.hasFDerivAt.comp z (hd.sub_const U₀)).congr_of_eventuallyEq hz.symm).unique
    l.hasFDerivAt
  rw [← hy]
  change b.ℓ (fderiv ℝ (fun w => (u w).1) z (e (y i))) = 0
  rw [hd.fderiv]
  exact (DFunLike.congr_fun eq (e (y i))).trans (h.physical.transverse i)

/-- The plane state vanishes locally. After projection the perturbation
thus agrees locally with the zero linear map applied to the same graph.
The argument includes the empty word. -/
theorem projected_zero (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (α : List κ) (L : State ι E →L[ℝ] ℝ)
    (hz : ∀ᶠ z in 𝓝 x, L (H ι E (u z)) = 0) :
    L (H ι E (mixed e α (u - v) x)) = 0 := by
  let M := L.comp (H ι E)
  have he : M ∘ (u - v) =ᶠ[𝓝 x] (0 : Q ι E →L[ℝ] ℝ) ∘ (u - v) := by
    filter_upwards [h.plane, hz] with z hp hl
    change L (H ι E (u z - v z)) = 0
    rw [map_sub, hp.1, sub_zero, hl]
  have hm := (Germ.mixed_eventuallyEq e α he).eq_of_nhds
  have huv : ContDiff ℝ ∞ (u - v) := hu.sub hv
  rw [Composition.mixed_projection e α huv M x,
    Composition.mixed_projection e α huv 0 x] at hm
  exact hm

/-- The two state columns used in the energy calculation satisfy the
label constraint at all orders. -/
theorem columns (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hj : (u x).2.1.1 ≠ 0)
    (α : List κ) :
    b.ℓ (mixed e α (u - v) x).2.2.1 = 0 ∧
    ∀ i, b.ℓ ((mixed e α (u - v) x).2.2.2 i) = 0 := by
  constructor
  · exact h.projected_zero hu hv α
      (b.ℓ.comp (ContinuousLinearMap.fst ℝ E (ι → E))) (h.fixed hu hj)
  · intro i
    let p : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj i
    exact h.projected_zero hu hv α
      (b.ℓ.comp (p.comp (ContinuousLinearMap.snd ℝ E (ι → E)))) (h.fixed_transverse hu i)

end Cusp.FromGraph.ChartData
