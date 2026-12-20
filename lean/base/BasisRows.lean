import Frame
import SmoothRows
import Mathlib.Data.Fintype.BigOperators

/-!
# From the solved vector equation to one scalar row

Index the summands by the state coordinates differentiated in time,
then the state and geometry coordinates differentiated transversely.
Only the first two groups carry J. The test L is fixed in the entire row.
-/
namespace Cusp.NormalRows
open Column Normal Frame
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Index (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  HIndex ι E ⊕ ((ι × HIndex ι E) ⊕ (ι × GIndex ι))

def dir (t : κ) (y : ι → κ) : Index ι E → κ
  | .inl _ => t
  | .inr (.inl j) => y j.1
  | .inr (.inr j) => y j.1

def component : Index ι E → Q ι E →L[ℝ] ℝ
  | .inl k => hrow ι E k
  | .inr (.inl j) => hrow ι E j.2
  | .inr (.inr j) => grow ι E j.2

variable (c : Q ι E → Coeff ι E) (m : Q ι E → Model ι E) (L : State ι E →L[ℝ] ℝ)

def base : Index ι E → Q ι E → ℝ
  | .inl k => fun z => L (timeOp (c z) (hvec ι E k))
  | .inr (.inl j) => fun z => L (spaceOp (c z) j.1 (hvec ι E j.2))
  | .inr (.inr j) => fun z => L (geomOp (c z) j.1 (gvec ι j.2))

def entry : Index ι E → Q ι E → ℝ
  | .inl k => fun z => (c z).J * base c L (.inl k) z
  | .inr (.inl j) => fun z => (c z).J * base c L (.inr (.inl j)) z
  | .inr (.inr j) => base c L (.inr (.inr j))

def forcing (z : Q ι E) :=
  L (Normal.source (c z) (m z) (extended (c z)).toLinearMap)

variable {c m}

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem forcing_zero {z : Q ι E} (hv : (c z).V = 0) (hw : ∀ i, (m z).W i = 0) :
    forcing c m L z = 0 := by
  rw [forcing, source_zero _ hv hw, map_zero]

theorem base_smooth {z : Q ι E} (h : SmoothAt c m z) (g : Gap (c z)) (j : Index ι E) :
    ContDiffAt ℝ ∞ (base c L j) z := by
  rcases j with k | (j | j)
  · exact L.contDiff.contDiffAt.comp z (h.timeOp g (hvec ι E k))
  · exact L.contDiff.contDiffAt.comp z (h.spaceOp g j.1 (hvec ι E j.2))
  · exact L.contDiff.contDiffAt.comp z (h.geomOp g j.1 (gvec ι j.2))

theorem entry_smooth {z : Q ι E} (h : SmoothAt c m z) (g : Gap (c z)) (j : Index ι E) :
    ContDiffAt ℝ ∞ (entry c L j) z := by
  rcases j with k | (j | j)
  · exact h.J.mul (base_smooth L h g (.inl k))
  · exact h.J.mul (base_smooth L h g (.inr (.inl j)))
  · exact base_smooth L h g (.inr (.inr j))

omit [DecidableEq ι] in
theorem forcing_smooth {z : Q ι E} (h : SmoothAt c m z) (g : Gap (c z)) :
    ContDiffAt ℝ ∞ (forcing c m L) z :=
  L.contDiff.contDiffAt.comp z (h.source g)

/-- A single constant bounds all unscaled matrix entries, even at J = 0. -/
theorem base_bound {K : Set (Q ι E)} (hk : IsCompact K)
    (hs : ∀ z ∈ K, SmoothAt c m z) (hg : ∀ z ∈ K, Gap (c z)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j z, z ∈ K → ‖base c L j z‖ ≤ B := by
  have hc (j : Index ι E) : ContinuousOn (base c L j) K :=
    fun z hz => (base_smooth L (hs z hz) (hg z hz) j).continuousAt.continuousWithinAt
  choose b hb using fun j => hk.exists_bound_of_continuousOn (hc j)
  refine ⟨∑ j, |b j|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro j z hz
  exact ((hb j z hz).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

set_option maxHeartbeats 1000000 in
theorem expand (e : κ → D) (t : κ) (y : ι → κ) (z : Q ι E) (x : D)
    {u v : D → Q ι E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    L ((c z).J • (timeOp (c z) (H ι E (Chain.mixed e [t] (u-v) x)) +
      ∑ i, spaceOp (c z) i (H ι E (Chain.mixed e [y i] (u-v) x))) +
      ∑ i, geomOp (c z) i (G ι E (Chain.mixed e [y i] (u-v) x))) =
    ∑ j : Index ι E, entry c L j z *
      Chain.mixed e [dir t y j] ((component j ∘ u) - (component j ∘ v)) x := by
  have ht := mixedH_sub e [t] hu hv x (L.comp (timeOp (c z)))
  have hy (i : ι) := mixedH_sub e [y i] hu hv x (L.comp (spaceOp (c z) i))
  have hg (i : ι) := mixedG_sub e [y i] hu hv x (L.comp (geomOp (c z) i))
  simp only [ContinuousLinearMap.comp_apply] at ht hy hg
  rw [map_add,map_smul,map_add,map_sum,map_sum,smul_eq_mul,ht]
  simp only [hy,hg,Fintype.sum_sum_type,Fintype.sum_prod_type,entry,base,component,dir,
    mul_add, Finset.mul_sum, mul_assoc]
  abel

end
end Cusp.NormalRows
