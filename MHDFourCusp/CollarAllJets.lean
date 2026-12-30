import MHDFourCusp.PressureLeibniz
import StripNorm

/-! At an ordinary (nondegenerate) Cartesian point, bounded spatial
jets on a fixed compact state range control mixed space-time jets
to the same order. There is no small-parameter loss in this lemma. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Set Filter Topology
open scoped ContDiff
variable {X E F S : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Q : S → Point → X} {z : S → Point} {K : Set X} {m N : ℕ}

def Bound (f : S → E) := ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖f p‖ ≤ C

namespace Bound
omit [NormedSpace ℝ E] in
theorem congr {u v : S → E} (h : Bound u) (e : ∀ p, u p = v p) : Bound v := by
  rwa [← funext e]
omit [NormedSpace ℝ E] in
theorem neg {u : S → E} (h : Bound u) : Bound (fun p => -u p) := by
  simpa only [Bound,norm_neg] using h
omit [NormedSpace ℝ E] in
theorem add {u v : S → E} (hu : Bound u) (hv : Bound v) :
    Bound (fun p => u p+v p) := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb⟩ := hv
  exact ⟨A+B,add_nonneg hA hB,fun p => (norm_add_le _ _).trans (add_le_add (ha p) (hb p))⟩
theorem apply {A : S → E →L[ℝ] F} {v : S → E} (hA : Bound A) (hv : Bound v) :
    Bound (fun p => A p (v p)) := by
  obtain ⟨C,hC,hc⟩ := hA
  obtain ⟨B,hB,hb⟩ := hv
  exact ⟨C*B,mul_nonneg hC hB,fun p => ((A p).le_opNorm _).trans
    (mul_le_mul (hc p) (hb p) (norm_nonneg _) hC)⟩
omit [NormedSpace ℝ E] in
theorem list {I : Type} (l : List I) (f : I → S → E) (h : ∀ i ∈ l, Bound (f i)) :
    Bound (fun p => (l.map fun i => f i p).sum) := by
  induction l with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i (by simp)).add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
omit [NormedSpace ℝ E] in
theorem uniform_finite {I : Type} (s : Finset I) (F : I → S → E)
    (h : ∀ i ∈ s, Bound (F i)) :
    ∃ C ≥ (0:ℝ), ∀ i ∈ s, ∀ p, ‖F i p‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | insert i s hi ih =>
    obtain ⟨A,hA,ha⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨B,hB,hb⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
    intro j hj p
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (ha p).trans (le_max_left _ _)
    · exact (hb j hj p).trans (le_max_right _ _)
end Bound

def Level (Q : S → Point → X) (z : S → Point) (N m : ℕ) :=
  ∀ α : Word, α.count none ≤ m → α.length ≤ N →
    Bound (fun p => jet α (Q p) (z p))

private theorem count_split {ι : Type} [DecidableEq ι] {α β γ : List ι}
    (h : (β,γ) ∈ Commutator.splits 0 α) (i : ι) (b : BEq ι) [@LawfulBEq ι b] :
    @List.count _ b i β + @List.count _ b i γ = @List.count _ b i α := by
  have he (l : List ι) : @List.count _ b i l = @List.count ι instBEqOfDecidableEq i l := by
    induction l with
    | nil => rfl
    | cons x t ih =>
      rw [@List.count_cons _ b,@List.count_cons ι instBEqOfDecidableEq,ih]
      by_cases hx : x = i <;> simp [hx]
  rw [he,he,he]
  exact Commutator.count_of_split h i

theorem products {α : Word} {i : Index} {f : X → X →L[ℝ] F}
    (h : Level Q z N m) (hm : (i::α).count none ≤ m) (hn : α.length+1 ≤ N)
    (hc : ∀ β : Word, β.count none ≤ α.count none → β.length ≤ α.length →
      Bound (fun p => jet β (f ∘ Q p) (z p))) :
    Bound (fun p => terms 0 α (f ∘ Q p) (step i (Q p)) (z p)) := by
  refine Bound.list (Commutator.splits 0 α)
    (fun u p => jet u.1 (f ∘ Q p) (z p) (jet u.2 (step i (Q p)) (z p))) ?_
  rintro ⟨β,γ⟩ hbg
  have hs := (Commutator.order_of_split hbg).2
  have ht : β.count none + γ.count none = α.count none := count_split hbg none inferInstance
  have hh := h (i::γ) (by rw [List.count_cons] at hm ⊢; omega) (by simp; omega)
  exact (hc β (by omega) (by omega)).apply hh

theorem composition (hK : IsCompact K) (hk : ∀ p, Q p (z p) ∈ K)
    (hQ : ∀ p, ContDiffAt ℝ ∞ (Q p) (z p)) (h : Level Q z N m) {f : X → E}
    (hf : ∀ u ∈ K, ContDiffAt ℝ ∞ f u) {α : Word}
    (hm : α.count none ≤ m) (ht : α.length ≤ N) :
    Bound (fun p => jet α (f ∘ Q p) (z p)) := by
  have base {Y : Type} [NormedAddCommGroup Y] {g : X → Y} (hg : ContinuousOn g K) :
      Bound (fun p => g (Q p (z p))) := by
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hg
    exact ⟨max 0 C,le_max_left _ _,fun p => (hC _ (hk p)).trans (le_max_right _ _)⟩
  generalize hn : α.length = n
  induction n using Nat.strong_induction_on generalizing E α with
  | h n ih =>
    cases α with
    | nil => exact base (fun _ hu => (hf _ hu).continuousAt.continuousWithinAt)
    | cons i γ =>
      have hd (u) (hu : u ∈ K) : ContDiffAt ℝ ∞ (fderiv ℝ f) u :=
        (hf u hu).fderiv_right (by simp)
      have hm' : γ.count none ≤ m := by rw [List.count_cons] at hm; omega
      simp only [List.length_cons] at ht hn
      have hh := products (f := fderiv ℝ f) h hm ht
        (fun β hb hl => ih β.length (by omega) hd (hb.trans hm') (by omega) rfl)
      apply hh.congr
      intro p
      have hc := chain (hQ p) (hf _ (hk p)) (α := i::γ) (by simp)
      simpa only [nonlinear,jet_cons,separate] using hc.symm

theorem all (hK : IsCompact K) (hk : ∀ p, Q p (z p) ∈ K)
    (hQ : ∀ p, ContDiffAt ℝ ∞ (Q p) (z p)) (A : Fin 3 → X → X →L[ℝ] X)
    (hA : ∀ i u, u ∈ K → ContDiffAt ℝ ∞ (A i) u)
    (hs : ∀ p, step none (Q p) =ᶠ[𝓝 (z p)]
      fun y => -(∑ i, A i (Q p y) (step (some i) (Q p) y)))
    (hsp : ∀ α : Word, none ∉ α → α.length ≤ N → Bound (fun p => jet α (Q p) (z p))) :
    ∀ m, Level Q z N m := by
  intro m
  induction m with
  | zero =>
    intro α hm hn
    exact hsp α (List.count_eq_zero.mp (by omega)) hn
  | succ m ih =>
    intro α hm hn
    by_cases ha : none ∈ α
    · let γ := α.erase none
      have hpos : 0 < α.length := List.length_pos_of_mem ha
      have ht : γ.count none ≤ m := by unfold γ; rw [List.count_erase_self]; omega
      have hl : γ.length+1 = α.length := by unfold γ; rw [List.length_erase_of_mem ha]; omega
      have hb (i : Fin 3) : Bound
          (fun p => terms 0 γ (A i ∘ Q p) (step (some i) (Q p)) (z p)) := by
        refine products ih (by simpa using ht) (hl.trans_le hn) ?_
        intro β hβ hb
        exact composition hK hk hQ ih (hA i) (hβ.trans ht) (by omega)
      refine ((hb 0).add ((hb 1).add (hb 2))).neg.congr ?_
      intro p
      have h0 := leibniz ((hA 0 _ (hk p)).comp _ (hQ p)) (step_smooth (hQ p) (some 0)) γ
      have h1 := leibniz ((hA 1 _ (hk p)).comp _ (hQ p)) (step_smooth (hQ p) (some 1)) γ
      have h2 := leibniz ((hA 2 _ (hk p)).comp _ (hQ p)) (step_smooth (hQ p) (some 2)) γ
      rw [← h0,← h1,← h2,← jet_add ((hA 1 _ (hk p)).comp _ (hQ p) |>.clm_apply (step_smooth (hQ p) _))
          ((hA 2 _ (hk p)).comp _ (hQ p) |>.clm_apply (step_smooth (hQ p) _)),
        ← jet_add ((hA 0 _ (hk p)).comp _ (hQ p) |>.clm_apply (step_smooth (hQ p) _))
          (((hA 1 _ (hk p)).comp _ (hQ p) |>.clm_apply (step_smooth (hQ p) _)).add
          ((hA 2 _ (hk p)).comp _ (hQ p) |>.clm_apply (step_smooth (hQ p) _)))]
      have hg := (jet_congr (hs p) γ).self_of_nhds
      rw [PressureWord.restore (hQ p) ha |>.symm,hg]
      simp only [Fin.sum_univ_three,add_assoc]
      -- linearly pull the minus sign through the ordered word
      have h := (((hA 0 _ (hk p)).comp _ (hQ p)).clm_apply (step_smooth (hQ p) (some 0))).add
        ((((hA 1 _ (hk p)).comp _ (hQ p)).clm_apply (step_smooth (hQ p) (some 1))).add
         (((hA 2 _ (hk p)).comp _ (hQ p)).clm_apply (step_smooth (hQ p) (some 2))))
      simpa using (jet_linear h (-ContinuousLinearMap.id ℝ X) γ).symm
    · exact hsp α ha hn

theorem uniform_words (h : ∀ m, Level Q z N m) :
    ∃ C ≥ (0:ℝ), ∀ α : Word, α.length ≤ N → ∀ p, ‖jet α (Q p) (z p)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := Bound.uniform_finite (StripNorm.words Index N)
    (fun α p => jet α (Q p) (z p)) (fun α ha =>
      h (α.count none) α le_rfl (StripNorm.mem_words.mp ha))
  exact ⟨C,hC,fun α ha => h α (StripNorm.mem_words.mpr ha)⟩

end MHDFourCusp.MHD.PressureWord.Ordinary
end

#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.composition
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.all
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.uniform_words
