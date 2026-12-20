import Indexing
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Subtracting the reference in a single multilinear term

Keep every copy of a repeated derivative distinct. Expanding the multilinear
term over subsets isolates the empty subset. Only that term needs the
Lipschitz estimate on the coefficient. This also covers order zero.
-/
namespace Cusp.Contraction
open MeasureTheory Set Slice
open scoped ContDiff
noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Both constants are uniform on the fixed compact convex set, independently
of the values of the graph and reference there. -/
theorem uniform {K : Set E} (hk : IsCompact K) (hv : Convex ℝ K)
    {f : E → G} (hf : ContDiff ℝ 1 f) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x ∈ K, ‖f x‖ ≤ L) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * ‖x-y‖ := by
  have hd : ContinuousOn (fderiv ℝ f) K :=
    (hf.fderiv_right (m := 0) (by simp)).continuous.continuousOn
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hd
  let L := max 0 (max A B)
  have ha : A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,le_max_left _ _,fun x hx => (hA x hx).trans ha,?_⟩
  intro x hx y hy
  exact hv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable le_rfl z) (fun z hz => (hB z hz).trans hb) hy hx

theorem coefficient {K : Set E} (hk : IsCompact K) (hv : Convex ℝ K)
    {f : E → G} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ L) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ L * ‖x-y‖ :=
  uniform hk hv (f := iteratedFDeriv ℝ k f)
    ((contDiff_infty.mp hf (1 + k)).iteratedFDeriv_right (by simp))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Multi (ι E G : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :=
  ContinuousMultilinearMap ℝ (fun _ : ι => E) G

theorem expand (A B : Multi ι E G) (u v : ι → E) :
    A u - B v = (A - B) v +
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).erase ∅, A (S.piecewise (u-v) v) := by
  have h := A.map_add_univ (u-v) v
  rw [sub_add_cancel, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at h
  rw [h, ContinuousMultilinearMap.sub_apply, Finset.piecewise_empty]
  abel

/-- Reference inputs outside S contribute only fixed constants. -/
theorem partial_bound (S : Finset ι) (A : Multi ι E G) (h v : ι → E)
    {B : ι → ℝ} {L : ℝ} (hA : ‖A‖ ≤ L) (hb : ∀ i, ‖v i‖ ≤ B i) :
    ‖A (S.piecewise h v)‖ ≤ (L * ∏ i ∈ Sᶜ, B i) * ‖∏ i ∈ S, ‖h i‖‖ := by
  have hmain := A.le_opNorm (S.piecewise h v)
  rw [← Finset.prod_compl_mul_prod S] at hmain
  simp only [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => norm_nonneg _))]
  rw [mul_assoc]
  refine hmain.trans (mul_le_mul hA ?_ (by positivity) ((norm_nonneg _).trans hA))
  refine mul_le_mul ?_ ?_ (by positivity) (Finset.prod_nonneg fun i _ => (norm_nonneg _).trans (hb i))
  · apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro i hi
    rw [Finset.piecewise_eq_of_not_mem S h v (Finset.mem_compl.mp hi)]
    exact hb i
  · exact le_of_eq (Finset.prod_congr rfl fun i hi => by rw [Finset.piecewise_eq_of_mem S h v hi])

variable {T Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {P : Family T Ω} {w : T → ℝ}

/-- Every nonempty subset is charged to a product of perturbations.
The empty subset is charged to the coefficient difference. -/
theorem difference (A B : T → Ω → Multi ι E G) (u v : T → Ω → ι → E)
    (hw : ∀ s, 0 ≤ w s)
    {C : ι → ℝ} (hc : ∀ i, 0 ≤ C i) (hv : ∀ s z i, ‖v s z i‖ ≤ C i)
    {L : ℝ} (hl : 0 ≤ L) (hA : ∀ s z, ‖A s z‖ ≤ L)
    (coef : Control m P w (fun s z => A s z - B s z))
    (products : ∀ S : Finset ι, S.Nonempty →
      Control m P w (fun s z => ∏ i ∈ S, ‖u s z i - v s z i‖)) :
    Control m P w (fun s z => A s z (u s z) - B s z (v s z)) := by
  have base : Control m P w (fun s z => (A s z - B s z) (v s z)) := by
    refine coef.scale (C := ∏ i, C i) (Finset.prod_nonneg fun i _ => hc i) ?_
    intro s z
    rw [mul_comm]
    exact (A s z - B s z).le_opNorm_mul_prod_of_le (hv s z)
  let R := (Finset.univ : Finset (Finset ι)).erase ∅
  have many := Control.sum (m := m) (P := P) R
    (fun S s z => A s z (S.piecewise (u s z - v s z) (v s z))) hw (by
      intro S hS
      have hn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
      refine (products S hn).scale (C := L * ∏ i ∈ Sᶜ, C i)
        (mul_nonneg hl (Finset.prod_nonneg fun i _ => hc i)) ?_
      intro s z
      exact partial_bound S (A s z) (u s z - v s z) (v s z) (hA s z) (hv s z))
  exact (base.add many hw).of_eq fun s z => expand _ _ _ _

end
end Cusp.Contraction
