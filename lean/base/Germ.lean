import Fine

/-!
# Locality of the differentiated rows

A smooth extension may change the coefficients outside the state chart.
At x the row only uses their germs at the actual value u x and the reference
value v x. Continuity at x pulls these two germs back to the coordinate domain.
The argument also covers the empty derivative word.
-/

namespace Cusp.Germ

open Filter Composition Chain
open scoped Topology

variable {ι τ D Q F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Q] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : D} {u v : D → Q}

theorem mixed_eventuallyEq (e : ι → D) (α : List ι) {a b : D → F}
    (h : a =ᶠ[𝓝 x] b) : mixed e α a =ᶠ[𝓝 x] mixed e α b := by
  induction α generalizing a b with
  | nil => exact h
  | cons i α ih =>
    rw [mixed_cons, mixed_cons]
    apply ih
    exact (h.fderiv (𝕜 := ℝ)).mono fun _ he =>
      congrArg (fun L : D →L[ℝ] F => L (e i)) he

theorem directional_congr (e : ι → D) (i : ι) {a b : Q → F}
    (hu : ContinuousAt u x) (ha : a =ᶠ[𝓝 (u x)] b) :
    directional e i (a ∘ u) x = directional e i (b ∘ u) x :=
  (mixed_eventuallyEq e [i] (ha.comp_tendsto hu)).eq_of_nhds

theorem mixed_congr (e : ι → D) (α : List ι) {a b : Q → F}
    (hu : ContinuousAt u x) (ha : a =ᶠ[𝓝 (u x)] b) :
    mixed e α (a ∘ u) x = mixed e α (b ∘ u) x :=
  (mixed_eventuallyEq e α (ha.comp_tendsto hu)).eq_of_nhds

/-- Each ordered split differentiates the coefficient along a subword.
Equality of germs preserves every summand with its multiplicity. -/
theorem terms_congr (e : ι → D) (k : ℕ) (α : List ι) {a b : D → ℝ}
    (h : a =ᶠ[𝓝 x] b) (Y : D → ℝ) :
    Commutator.terms (Commutator.directional e) k α a Y x =
      Commutator.terms (Commutator.directional e) k α b Y x := by
  unfold Commutator.terms
  induction Commutator.splits k α with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.mul_apply,
      (Difference.mixed_congr e s.1 h).eq_of_nhds, ih]

variable [Fintype τ] [NormedSpace ℝ Q] {A A' : τ → Q → ℝ} {f f' : Q → ℝ}

theorem row_congr (e : ι → D) (ν : τ → ι) {a b : τ → D → ℝ} (z : τ → D → ℝ)
    (h : ∀ j, a j =ᶠ[𝓝 x] b j) :
    Difference.row e ν a z =ᶠ[𝓝 x] Difference.row e ν b z := by
  have hd : ∀ᶠ y in 𝓝 x, ∀ j, a j y = b j y := eventually_all.mpr h
  refine hd.mono fun y hy => ?_
  simp only [Difference.row, Finset.sum_apply, Pi.mul_apply, hy]

/-- The forcing contains the difference of the two coefficients. The
commutator contains the actual coefficient alone. -/
theorem source_congr (e : ι → D) (ν : τ → ι) (α : List ι) (Z : τ → Q →L[ℝ] ℝ)
    (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hAu : ∀ j, A j =ᶠ[𝓝 (u x)] A' j) (hAv : ∀ j, A j =ᶠ[𝓝 (v x)] A' j)
    (hfu : f =ᶠ[𝓝 (u x)] f') (hfv : f =ᶠ[𝓝 (v x)] f') :
    source e ν α A Z f u v x = source e ν α A' Z f' u v x := by
  have hΔ (j : τ) : (entries A u - entries A v) j =ᶠ[𝓝 x]
      (entries A' u - entries A' v) j :=
    ((hAu j).comp_tendsto hu).sub ((hAv j).comp_tendsto hv)
  have hforce : Difference.forcing e ν (entries A u) (entries A v) (components Z v)
      (f ∘ u) (f ∘ v) =ᶠ[𝓝 x] Difference.forcing e ν (entries A' u) (entries A' v)
        (components Z v) (f' ∘ u) (f' ∘ v) :=
    ((hfu.comp_tendsto hu).sub (hfv.comp_tendsto hv)).sub
      (row_congr e ν (components Z v) hΔ)
  unfold source Difference.error
  rw [Pi.sub_apply, Pi.sub_apply, (Difference.mixed_congr e α hforce).eq_of_nhds]
  refine congrArg (_ - ·) ?_
  simp only [Difference.commutator, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => terms_congr e 1 α ((hAu j).comp_tendsto hu) _

/-- The restricted differential acts at the actual value, so no reference
coefficient germ is needed here. -/
theorem limited_congr (e : ι → D) (ν : τ → ι) (α : List ι) (Z : τ → Q →L[ℝ] ℝ)
    (πH : Q →L[ℝ] Q) (v : D → Q)
    (hAu : ∀ j, A j =ᶠ[𝓝 (u x)] A' j) (hfu : f =ᶠ[𝓝 (u x)] f') :
    limited e ν α A Z f πH u v x = limited e ν α A' Z f' πH u v x := by
  simp only [limited, rowFunctional_apply, hfu.fderiv_eq (𝕜 := ℝ),
    fun j => (hAu j).fderiv_eq (𝕜 := ℝ)]

variable [DecidableEq ι]

theorem timeTerm_congr (e : ι → D) (t : ι) (ν : τ → ι) (α : List ι)
    (Z : τ → Q →L[ℝ] ℝ) (v : D → Q) (hu : ContinuousAt u x)
    (hAu : ∀ j, A j =ᶠ[𝓝 (u x)] A' j) :
    timeTerm e t ν α A Z u v x = timeTerm e t ν α A' Z u v x := by
  have hd (j : τ) : Commutator.directional e t (A j ∘ u) x =
      Commutator.directional e t (A' j ∘ u) x := directional_congr e t hu (hAu j)
  simp only [timeTerm, hd]

theorem corrected_congr (e : ι → D) (t : ι) (ν : τ → ι) (α : List ι)
    (Z : τ → Q →L[ℝ] ℝ) (πH : Q →L[ℝ] Q) (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hAu : ∀ j, A j =ᶠ[𝓝 (u x)] A' j) (hAv : ∀ j, A j =ᶠ[𝓝 (v x)] A' j)
    (hfu : f =ᶠ[𝓝 (u x)] f') (hfv : f =ᶠ[𝓝 (v x)] f') :
    corrected e t ν α A Z f πH u v x = corrected e t ν α A' Z f' πH u v x := by
  unfold corrected
  rw [source_congr e ν α Z hu hv hAu hAv hfu hfv,
    timeTerm_congr e t ν α Z v hu hAu, limited_congr e ν α Z πH v hAu hfu]

end Cusp.Germ
