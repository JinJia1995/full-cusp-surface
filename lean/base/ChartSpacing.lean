import JointEnergy

/-!
# Spacing, its rate and the minimum on each time slice

The spacing and its time derivative are read from the graph and its first
time derivative. Compactness supplies a minimizing label separately on
each slice.
-/
namespace Cusp.StripNorm
open MeasureTheory Chain Frame Set
open scoped ContDiff
noncomputable section

variable {ι E κ D Ω : Type*} [Fintype ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def graphJ (q : D → Q ι E) (X : ℝ → Ω → D) (s : ℝ) (z : Ω) : ℝ :=
  (q (X s z)).2.1.1

def graphRate (e : κ → D) (t : κ) (q : D → Q ι E) (X : ℝ → Ω → D)
    (s : ℝ) (z : Ω) : ℝ :=
  (mixed e [t] q (X s z)).2.1.1

def leastSpacing (J : ℝ → Ω → ℝ) (s : ℝ) : ℝ :=
  sInf (Set.range (J s))

variable [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  {q : D → Q ι E} {X : ℝ → Ω → D} {e : κ → D} {t : κ} {t₀ t₁ : ℝ}

theorem graph_motion (hq : ContDiff ℝ ∞ q) (hX : Continuous (Function.uncurry X))
    (velocity : ∀ s ∈ Icc t₀ t₁, ∀ z, HasDerivAt (fun τ => X τ z) (e t) s) :
    Spacing.Slab (graphJ q X) (graphRate e t q X) (leastSpacing (graphJ q X)) t₀ t₁ := by
  have hj : Continuous (fun p : ℝ × Ω => graphJ q X p.1 p.2) :=
    (hq.continuous.comp hX).snd.fst.fst
  refine ⟨hj,((Composition.smooth e [t] hq).continuous.comp hX).snd.fst.fst,?_,?_⟩
  · intro s hs z
    have hd : HasDerivAt (fun τ => q (X τ z)) (mixed e [t] q (X s z)) s :=
      ((contDiff_infty_iff_fderiv.mp hq).1 _).hasFDerivAt.comp_hasDerivAt s
        (velocity s (Ico_subset_Icc_self hs) z)
    exact (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).hasFDerivAt.comp_hasDerivAt s
      ((G ι E).hasFDerivAt.comp_hasDerivAt s hd)
  · intro s _
    have h : Continuous (graphJ q X s) := hj.comp (continuous_const.prodMk continuous_id)
    exact (isCompact_range h).isLeast_sInf (range_nonempty _)

end
end Cusp.StripNorm
