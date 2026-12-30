import MHDFourCusp.GraphJetChain
import MHDFourCusp.DifferenceTame

/-!
# Eliminating time derivatives through order six

At each event use the sum E of the norms of all strictly positive
spatial jets through order six. For a positive-order factor of order
at most three we use min(1,E), with the low derivative bound absorbed
in the constant. At most one factor in a product of total order six
can have higher order. This keeps the result linear in E, which is
needed on the infinite cylinder.

We count time letters in the ordered physical word. The equation
replaces one time letter by a spatial letter. Every differentiated
coefficient in that replacement has strictly fewer time letters.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology
open Divergence (Field SolvesAt)
open PressureWord (step jet step_smooth jet_smooth terms)
open scoped ContDiff

variable {K : Set State} {B H L : ℝ} {n m a b : ℕ}

/-- The family excludes the undifferentiated state, which has a
nonzero background on the infinite cylinder. -/
abbrev PositiveSix := Σ k : Fin 6, Word (k.val+1)

def positiveSix (U : Field) (j : PositiveSix) := spaceJet j.2 U
def spatialSix (U : Field) (x : Point) := lengthSum (positiveSix U) x

theorem spatialSix_nonneg (U : Field) (x : Point) : 0 ≤ spatialSix U x :=
  lengthSum_nonneg _ _

private theorem one_le_total {ι : Type} [Fintype ι] (Y : ι → Field) (x : Point) (i : ι) :
    ‖Y i x‖ ≤ lengthSum Y x :=
  Finset.single_le_sum (f := fun j => ‖Y j x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem spaceJet_le_six (hn : 1 ≤ n) (hm : n ≤ 6) (β : Word n) (U : Field) (x : Point) :
    ‖spaceJet β U x‖ ≤ spatialSix U x := by
  cases n with
  | zero => omega
  | succ n =>
    let i : PositiveSix := ⟨⟨n,by omega⟩,β⟩
    exact one_le_total (positiveSix U) x i

namespace Six

/-- The local hypotheses require no open set of infinite smoothness. -/
structure At (K : Set State) (B : ℝ) (U : Field) (x : Point) : Prop where
  smooth : ContDiffAt ℝ ∞ U x
  solution : ∀ᶠ z in 𝓝 x, SolvesAt U z
  state : U x ∈ K
  low : ∀ k, 1 ≤ k → k ≤ 3 → ∀ β : Word k, ‖spaceJet β U x‖ ≤ B

structure Sample (K : Set State) (B : ℝ) where
  U : Field
  x : Point
  data : At K B U x

namespace Sample
variable (p : Sample K B)

def size := spatialSix p.U p.x
def weight (k : ℕ) := if k = 0 then 1 else if k ≤ 3 then min 1 p.size else p.size

theorem nonneg : 0 ≤ p.size := spatialSix_nonneg p.U p.x
theorem weight_nonneg (k) : 0 ≤ p.weight k := by
  unfold weight
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one p.nonneg
  · exact p.nonneg

theorem weight_le (hn : 1 ≤ n) : p.weight n ≤ p.size := by
  rw [weight,if_neg (by omega)]
  split
  · exact min_le_right _ _
  · exact le_rfl

theorem weight_one (hn : n ≤ 3) : p.weight n ≤ 1 := by
  rw [weight,if_pos hn]
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem weight_product (hab : a+b ≤ 6) :
    p.weight a * p.weight b ≤ p.weight (a+b) := by
  by_cases ha : a = 0
  · subst a
    simp [weight]
  by_cases hb : b = 0
  · subst b
    simp [weight]
  by_cases h : a+b ≤ 3
  · have he : p.weight a = p.weight (a+b) := by
      rw [weight,weight,if_neg ha,if_neg (show a+b ≠ 0 by omega),if_pos (show a ≤ 3 by omega),if_pos h]
    rw [he]
    exact mul_le_of_le_one_right (p.weight_nonneg _) (p.weight_one (by omega))
  · have he : p.weight (a+b) = p.size := by rw [weight,if_neg (by omega),if_neg h]
    rw [he]
    by_cases h₁ : a ≤ 3
    · exact (mul_le_of_le_one_left (p.weight_nonneg _) (p.weight_one h₁)).trans
        (p.weight_le (by omega))
    · exact (mul_le_of_le_one_right (p.weight_nonneg _) (p.weight_one (by omega))).trans
        (p.weight_le (by omega))

end Sample

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Uniform (n : ℕ) (v : Sample K B → E) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖v p‖ ≤ C * p.weight n

namespace Uniform
variable {u v : Sample K B → E}

omit [NormedSpace ℝ E] in
theorem congr (hu : Uniform n u) (he : ∀ p, u p = v p) : Uniform n v := by
  rwa [← funext he]

omit [NormedSpace ℝ E] in
theorem neg (hu : Uniform n u) : Uniform n (fun p => -u p) := by
  simpa only [Uniform,norm_neg] using hu

omit [NormedSpace ℝ E] in
theorem add (hu : Uniform n u) (hv : Uniform n v) : Uniform n (fun p => u p + v p) := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨D,hD,hd⟩ := hv
  refine ⟨A+D,add_nonneg hA hD,?_⟩
  intro p
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha p) (hd p))

theorem apply {f : Sample K B → E →L[ℝ] F} (hf : Uniform a f)
    (hu : Uniform b u) (hab : a+b ≤ 6) : Uniform (a+b) (fun p => f p (u p)) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨D,hD,hd⟩ := hu
  refine ⟨A*D,mul_nonneg hA hD,?_⟩
  intro p
  refine ((f p).le_opNorm _).trans ((mul_le_mul (ha p) (hd p) (norm_nonneg _)
    (mul_nonneg hA (p.weight_nonneg _))).trans ?_)
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (p.weight_product hab) (mul_nonneg hA hD)

omit [NormedSpace ℝ E] in
theorem list {ι : Type} (l : List ι) (f : ι → Sample K B → E)
    (h : ∀ i ∈ l, Uniform n (f i)) :
    Uniform n (fun p => (l.map (fun i => f i p)).sum) := by
  induction l with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i (by simp)).add (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

omit [NormedSpace ℝ E] in
theorem three (f : Fin 3 → Sample K B → E) (h : ∀ i, Uniform n (f i)) :
    Uniform n (fun p => ∑ i, f i p) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end Uniform

variable {α : PressureWord.Word}

/-- A bound on the undifferentiated coefficient comes only from K. -/
theorem coefficient (hK : IsCompact K) {f : State → E}
    (hf : ∀ u ∈ K, ContDiffAt ℝ ∞ f u) :
    Uniform 0 (fun p : Sample K B => f (p.U p.x)) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn f K from fun u hu => (hf u hu).continuousAt.continuousWithinAt)
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro p
  simpa only [Sample.weight,if_true,mul_one] using
    (hC _ p.data.state).trans (le_max_right 0 C)

theorem spatial (hK : IsCompact K) (ha : none ∉ α) (hn : α.length ≤ 6) :
    Uniform α.length (fun p : Sample K B => jet α p.U p.x) := by
  by_cases hz : α.length = 0
  · have he := List.length_eq_zero_iff.mp hz
    subst α
    exact coefficient (f := id) hK (fun _ _ => contDiffAt_id)
  obtain ⟨β,hβ⟩ := JetEstimate.spatial_word ha
  refine ⟨max 1 B,zero_le_one.trans (le_max_left _ _),?_⟩
  intro p
  have hu : ‖jet α p.U p.x‖ ≤ p.size := by
    simpa only [spaceJet,hβ] using spaceJet_le_six (by omega) hn β p.U p.x
  rw [Sample.weight,if_neg hz]
  have hm : ‖jet α p.U p.x‖ ≤ max 1 B * p.size :=
    hu.trans (le_mul_of_one_le_left p.nonneg (le_max_left _ _))
  split
  · rename_i hk
    have hv : ‖jet α p.U p.x‖ ≤ B := by
      simpa only [spaceJet,hβ] using p.data.low _ (by omega) hk β
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans (le_max_left (1:ℝ) B)),mul_one]
    exact le_min (hv.trans (le_max_right _ _)) hm
  · exact hm

/-- The induction hypothesis for all words with at most m time
letters. Its total order cap remains fixed. -/
def Level (K : Set State) (B : ℝ) (m : ℕ) :=
  ∀ α : PressureWord.Word, α.count none ≤ m → α.length ≤ 6 →
    Uniform α.length (fun p : Sample K B => jet α p.U p.x)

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

theorem products {i : PressureWord.Index} {f : State → State →L[ℝ] E}
    (h : Level K B m) (hm : (i::α).count none ≤ m) (hn : α.length+1 ≤ 6)
    (hc : ∀ β : PressureWord.Word, β.count none ≤ α.count none → β.length ≤ α.length →
      Uniform β.length (fun p : Sample K B => jet β (f ∘ p.U) p.x)) :
    Uniform (α.length+1)
      (fun p : Sample K B => terms 0 α (f ∘ p.U) (step i p.U) p.x) := by
  refine Uniform.list (Commutator.splits 0 α)
    (fun u p => jet u.1 (f ∘ p.U) p.x (jet u.2 (step i p.U) p.x)) ?_
  rintro ⟨β,γ⟩ hbg
  have hs := (Commutator.order_of_split hbg).2
  have ht : β.count none + γ.count none = α.count none := count_split hbg none inferInstance
  have hh := h (i::γ) (by rw [List.count_cons] at hm ⊢; omega) (by simp; omega)
  have hv := (hc β (by omega) (by omega)).apply hh (by simp; omega)
  rw [List.length_cons,← add_assoc,hs] at hv
  simp only [PressureWord.jet_cons] at hv
  exact hv

theorem composition (hK : IsCompact K) (h : Level K B m) {f : State → E}
    (hf : ∀ u ∈ K, ContDiffAt ℝ ∞ f u)
    (hm : α.count none ≤ m) (hn : α.length ≤ n) (ht : α.length ≤ 6) :
    Uniform α.length (fun p : Sample K B => jet α (f ∘ p.U) p.x) := by
  induction n generalizing E α with
  | zero =>
    have he : α = [] := List.length_eq_zero_iff.mp (by omega)
    subst α
    exact coefficient hK hf
  | succ n ih =>
    cases α with
    | nil => exact coefficient hK hf
    | cons i γ =>
      have hd (u) (hu : u ∈ K) : ContDiffAt ℝ ∞ (fderiv ℝ f) u :=
        (hf u hu).fderiv_right (by simp)
      have hm' : γ.count none ≤ m := by rw [List.count_cons] at hm; omega
      rw [List.length_cons] at ht hn
      have hh := products (f := fderiv ℝ f) h hm ht
        (fun β hb hl => ih hd (hb.trans hm') (by omega) (by omega))
      exact hh.congr fun p => (JetEstimate.chain_all p.data.smooth (hf _ p.data.state)).symm

theorem eliminate {U : Field} {x : Point} (hu : ContDiffAt ℝ ∞ U x)
    (hs : ∀ᶠ z in 𝓝 x, SolvesAt U z) (α : PressureWord.Word) :
    jet α (step none U) x =
      -(∑ i : Fin 3, terms 0 α (symbol i ∘ U) (step (some i) U) x) := by
  have he := JetEstimate.one_equation hu hs α
  have ha (i : Fin 3) : terms 0 α (symbol i ∘ U) (step (some i) U) x =
      symbol i (U x) (step (some i) (jet α U) x) + JetEstimate.comm α U i x := by
    rw [PressureWord.separate,PressureWord.commute hu]
    rfl
  simp only [ha,PressureWord.commute hu]
  exact eq_neg_of_add_eq_zero_left he

theorem physical (hK : IsCompact K) (ho : K ⊆ Ω) (B : ℝ) (m : ℕ) : Level K B m := by
  induction m with
  | zero =>
    intro α hm hn
    exact spatial hK (List.count_eq_zero.mp (by omega)) hn
  | succ m ih =>
    intro α hm hn
    by_cases hα : none ∈ α
    · let γ := α.erase none
      have hpos : 0 < α.length := List.length_pos_of_mem hα
      have ht : γ.count none ≤ m := by unfold γ; rw [List.count_erase_self]; omega
      have hl : γ.length+1 = α.length := by unfold γ; rw [List.length_erase_of_mem hα]; omega
      have hs (i : Fin 3) : Uniform (γ.length+1) (fun p : Sample K B =>
          terms 0 γ (symbol i ∘ p.U) (step (some i) p.U) p.x) := by
        refine products ih (by simpa using ht) (hl.trans_le hn) ?_
        intro β hβ hb
        exact composition hK ih (fun _ hu => symbol_smooth i (ho hu)) (hβ.trans ht) hb (by omega)
      have hh := (Uniform.three _ hs).neg
      rw [hl] at hh
      exact hh.congr fun p => (eliminate p.data.smooth p.data.solution γ).symm.trans
        (PressureWord.restore p.data.smooth hα)
    · exact spatial hK hα hn

/-- A single word with any number of time directions. The estimate
is homogeneous in the positive spatial jets and has no constant term. -/
theorem physical_word (hK : IsCompact K) (ho : K ⊆ Ω) (B : ℝ)
    (ha : 1 ≤ α.length) (hb : α.length ≤ 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U x, At K B U x →
      ‖jet α U x‖ ≤ C * spatialSix U x := by
  obtain ⟨C,hC,h⟩ := physical hK ho B (α.count none) α le_rfl hb
  refine ⟨C,hC,?_⟩
  intro U x hu
  let p : Sample K B := ⟨U,x,hu⟩
  exact (h p).trans (mul_le_mul_of_nonneg_left (p.weight_le ha) hC)

end Six
end MHDFourCusp.MHD.CartesianEnergy
end
