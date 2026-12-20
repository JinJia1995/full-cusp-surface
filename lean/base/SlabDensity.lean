import Spatial
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Extending a local density from a regular slab

The chart and the derivative of the integrand need to be evaluated only
on the closed slab. Outside it, the rate is held at its endpoint value
and the value is continued along the corresponding tangent line.
In particular the two derivatives at the entrance coincide, as required
by the spatial differentiation theorem.
-/
namespace Cusp.Spatial.Density
open Set
open scoped Topology
noncomputable section

variable {a b τ : ℝ}

def clamp (a b t : ℝ) := max a (min b t)

theorem clamp_mem (hab : a ≤ b) (t : ℝ) : clamp a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem clamp_fixed (ht : τ ∈ Icc a b) : clamp a b τ = τ := by
  rw [clamp, min_eq_right ht.2, max_eq_right ht.1]

theorem clamp_cont (a b : ℝ) : Continuous (clamp a b) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Evaluate the affine approximation at the nearest time on the slab. -/
def extendValue (a b : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  f (clamp a b t) + (t - clamp a b t) * g (clamp a b t)

theorem extendValue_eq (f g : ℝ → ℝ) (ht : τ ∈ Icc a b) :
    extendValue a b f g τ = f τ := by
  simp [extendValue, clamp_fixed ht]

/-- At the left endpoint glue the affine derivative on the left to the
given derivative within the slab. Only the latter is used inside. -/
theorem extendValue_deriv {f g : ℝ → ℝ} (ht : τ ∈ Ico a b)
    (hd : HasDerivWithinAt f (g τ) (Icc a b) τ) :
    HasDerivAt (extendValue a b f g) (g τ) τ := by
  have right : HasDerivWithinAt (extendValue a b f g) (g τ) (Icc a b) τ :=
    hd.congr_of_mem (fun _ hs => extendValue_eq f g hs) (Ico_subset_Icc_self ht)
  rcases ht.1.eq_or_lt with he | he
  · subst τ
    have hlin : HasDerivAt (fun t => f a + (t-a) * g a) (g a) a := by
      simpa only [one_mul] using
        (((hasDerivAt_id' a).sub_const a).mul_const (g a)).const_add (f a)
    have left : HasDerivWithinAt (extendValue a b f g) (g a) (Iic a) a := by
      refine hlin.hasDerivWithinAt.congr_of_mem ?_ (mem_Iic.mpr le_rfl)
      intro t ht'
      have hc : clamp a b t = a := max_eq_left ((min_le_right b t).trans ht')
      rw [extendValue, hc]
    exact (left.union right).hasDerivAt
      (Filter.mem_of_superset (Iic_mem_nhds ht.2) Iic_subset_Iic_union_Icc)
  · exact right.hasDerivAt (Icc_mem_nhds he ht.2)

variable {Ω D : Type*} [TopologicalSpace Ω] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {X : ℝ → Ω → D} {e₀ : D} {F : D → ℝ} {χ : Ω → ℝ}

omit [NormedSpace ℝ D] in
theorem continuous_chart (hab : a ≤ b) (hX : Continuous (Function.uncurry X))
    (hF : ∀ t ∈ Icc a b, ∀ z, ContinuousAt F (X t z)) :
    Continuous (fun p : ℝ × Ω => F (X (clamp a b p.1) p.2)) := by
  have hc : Continuous (fun p : ℝ × Ω => X (clamp a b p.1) p.2) :=
    hX.comp (((clamp_cont a b).comp continuous_fst).prodMk continuous_snd)
  exact continuous_iff_continuousAt.mpr fun p =>
    (hF _ (clamp_mem hab p.1) p.2).comp
      (f := fun q : ℝ × Ω => X (clamp a b q.1) q.2) (x := p) hc.continuousAt

/-- The cutoff is spatial, so it contributes no term to the time rate.
No differentiability is imposed on the integrand off the chart image. -/
def ofChart (hab : a ≤ b) (hX : Continuous (Function.uncurry X))
    (hvel : ∀ t ∈ Ico a b, ∀ z, HasDerivAt (fun s => X s z) e₀ t)
    (hF : ∀ t ∈ Icc a b, ∀ z, ContDiffAt ℝ 1 F (X t z)) (hχ : Continuous χ) :
    Density Ω a b := by
  let V (t : ℝ) (z : Ω) := F (X t z)
  let G (t : ℝ) (z : Ω) := fderiv ℝ F (X t z) e₀
  have hv : Continuous (fun p : ℝ × Ω => V (clamp a b p.1) p.2) :=
    continuous_chart hab hX (F := F) (fun t ht z => (hF t ht z).continuousAt)
  have hg : Continuous (fun p : ℝ × Ω => G (clamp a b p.1) p.2) := by
    refine continuous_chart hab hX (F := fun x => fderiv ℝ F x e₀) ?_
    intro t ht z
    exact (((hF t ht z).fderiv_right (m := 0) (by simp)).clm_apply
      (contDiffAt_const (c := e₀))).continuousAt
  have hc : Continuous (fun p : ℝ × Ω => χ p.2 ^ 2) := (hχ.comp continuous_snd).pow 2
  refine ⟨fun t z => χ z ^ 2 * extendValue a b (fun s => V s z) (fun s => G s z) t,
    fun t z => χ z ^ 2 * G (clamp a b t) z,
    hc.mul (hv.add ((continuous_fst.sub ((clamp_cont a b).comp continuous_fst)).mul hg)),
    hc.mul hg, ?_⟩
  intro t ht z
  have hmem := Ico_subset_Icc_self ht
  change HasDerivAt _ (χ z ^ 2 * G (clamp a b t) z) t
  rw [clamp_fixed hmem]
  have hd : HasDerivAt (fun r => V r z) (G t z) t :=
    ((hF t hmem z).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t (hvel t ht z)
  exact (extendValue_deriv (g := fun s => G s z) ht hd.hasDerivWithinAt).const_mul _

theorem ofChart_val (hab : a ≤ b) (hX : Continuous (Function.uncurry X))
    (hvel : ∀ t ∈ Ico a b, ∀ z, HasDerivAt (fun s => X s z) e₀ t)
    (hF : ∀ t ∈ Icc a b, ∀ z, ContDiffAt ℝ 1 F (X t z)) (hχ : Continuous χ)
    (hτ : τ ∈ Icc a b) (z : Ω) :
    (ofChart hab hX hvel hF hχ).val τ z = χ z ^ 2 * F (X τ z) := by
  change χ z ^ 2 * extendValue a b (fun s => F (X s z))
    (fun s => fderiv ℝ F (X s z) e₀) τ = _
  rw [extendValue_eq _ _ hτ]

theorem ofChart_rate (hab : a ≤ b) (hX : Continuous (Function.uncurry X))
    (hvel : ∀ t ∈ Ico a b, ∀ z, HasDerivAt (fun s => X s z) e₀ t)
    (hF : ∀ t ∈ Icc a b, ∀ z, ContDiffAt ℝ 1 F (X t z)) (hχ : Continuous χ)
    (hτ : τ ∈ Icc a b) (z : Ω) :
    (ofChart hab hX hvel hF hχ).rate τ z = χ z ^ 2 * fderiv ℝ F (X τ z) e₀ := by
  change χ z ^ 2 * fderiv ℝ F (X (clamp a b τ) z) e₀ = _
  rw [clamp_fixed hτ]

end
end Cusp.Spatial.Density
