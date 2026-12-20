import ZLoss
import Coefficients

/-!
# Uniform first derivative bounds for the state column

We first bound one coefficient and its Fréchet derivative on a compact
set of graph values. The chain rule then needs only a first derivative
of the actual graph in the chosen direction. The construction applies
to scalar, vector and operator valued coefficients.
-/

namespace Cusp.ZLoss

open Chain Frame
open scoped ContDiff
noncomputable section

variable {ι κ T Ω D E F : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : κ → D} {q : T → D → Q ι E} {X : T → Ω → D}

/-- The derivative bound is the product of a compact operator bound
and the given graph derivative bound L. -/
theorem entry_bound (A : Q ι E → F) (j : κ) {K : Set (Q ι E)}
    (hk : IsCompact K) (ha : ∀ z ∈ K, ContDiffAt ℝ ∞ A z)
    (hq : ∀ s, ContDiff ℝ ∞ (q s)) (here : ∀ s z, q s (X s z) ∈ K)
    {L : ℝ} (hl : 0 ≤ L) (hd : ∀ s z, ‖mixed e [j] (q s) (X s z)‖ ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s z, ‖A (q s (X s z))‖ ≤ B ∧
      ‖directional e j (A ∘ q s) (X s z)‖ ≤ B := by
  have hc : ContinuousOn A K := fun z hz => (ha z hz).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (fderiv ℝ A) K := fun z hz =>
    ((ha z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn hc'
  let B := max C (max R 0 * L)
  have h₁ : 0 ≤ max R 0 := le_max_right _ _
  have h₂ : max R 0 * L ≤ B := le_max_right _ _
  refine ⟨B, (mul_nonneg h₁ hl).trans h₂, fun s z =>
    ⟨(hC _ (here s z)).trans (le_max_left _ _), ?_⟩⟩
  have hA := (ha _ (here s z)).differentiableAt (by simp)
  have hq' := (contDiff_infty_iff_fderiv.mp (hq s)).1 (X s z)
  rw [directional, fderiv_comp _ hA hq', ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul ((hR _ (here s z)).trans (le_max_left _ _))
      (hd s z) (norm_nonneg _) h₁).trans h₂)

variable [DecidableEq ι]

/-- One constant controls M, all Cᵢ and V and the corresponding entries
of the change array used by the product rule. The regularity of each
symbol is required only at points of the chosen compact set. -/
theorem bounds (b : Normal.Symbols ι E) (j : κ) {K : Set (Q ι E)}
    (hk : IsCompact K) (hs : ∀ z ∈ K, b.RegularAt z)
    (hq : ∀ s, ContDiff ℝ ∞ (q s)) (here : ∀ s z, q s (X s z) ∈ K)
    {L : ℝ} (hl : 0 ≤ L) (hd : ∀ s z, ‖mixed e [j] (q s) (X s z)‖ ≤ L) :
    ∃ B : ℝ, Bounds e j X (fun s => b.coeff ∘ q s) B := by
  obtain ⟨M,hM,hm⟩ := entry_bound (fun z => (b.coeff z).M) j hk
    (fun z hz => (hs z hz).smooth.M) hq here hl hd
  obtain ⟨V,hV,hv⟩ := entry_bound (fun z => (b.coeff z).V) j hk
    (fun z hz => (hs z hz).smooth.V) hq here hl hd
  have hi (i : ι) := entry_bound (fun z => (b.coeff z).C i) j hk
    (fun z hz => (hs z hz).smooth.transverse i) hq here hl hd
  choose C hC hc using hi
  let B := M + V + ∑ i, C i
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  have hmB : M ≤ B := (le_add_of_nonneg_right hV).trans (le_add_of_nonneg_right hsum)
  have hvB : V ≤ B := (le_add_of_nonneg_left hM).trans (le_add_of_nonneg_right hsum)
  have hcB (i : ι) : C i ≤ B :=
    (Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (add_nonneg hM hV))
  refine ⟨B, hM.trans hmB, ?_, fun s z => (hm s z).1.trans hmB,
    fun i s z => (hc i s z).1.trans (hcB i), fun s z => (hv s z).1.trans hvB,
    fun s z => (hm s z).2.trans hmB, fun i s z => (hc i s z).2.trans (hcB i),
    fun s z => (hv s z).2.trans hvB⟩
  intro s z
  have h := (hs _ (here s z)).smooth
  have hq' : ContDiffAt ℝ ∞ (q s) (X s z) := (hq s).contDiffAt
  exact ⟨(h.M.comp _ hq').of_le (by simp),
    fun i => ((h.transverse i).comp _ hq').of_le (by simp),
    (h.V.comp _ hq').of_le (by simp)⟩

end
end Cusp.ZLoss
