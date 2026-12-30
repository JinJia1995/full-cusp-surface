import MHDFourCusp.DifferenceCurrent
import MHDFourCusp.PressureLeibniz

/-!
# Ordered spatial derivatives of the difference equation

We use ordered words rather than multi-indices. Thus the commutator
is a sum over allocations of the derivative positions to the coefficient
and to the differentiated state. Every term has at least one derivative
on its coefficient. The term with no such derivative is kept on the
left for the unknown and estimated on the right for the reference field.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology
open Divergence (dt dx spatial SolvesAt)
open PressureWord (step jet jet_cons jet_smooth step_smooth jet_add jet_congr jet_linear
  jet_zero commute terms leibniz separate)
open scoped ContDiff

/-- An ordered word of k spatial derivatives. -/
abbrev Word (k : ℕ) := Fin k → Fin 3

variable {k n P : ℕ} {U V W : Divergence.Field} {x : Point}
  {G L ε : ℝ} {K : Set State}

def spaceJet (α : Word k) (W : Divergence.Field) : Divergence.Field :=
  jet ((List.ofFn α).map some) W

def topSize (k : ℕ) (W : Divergence.Field) (x : Point) : ℝ :=
  ∑ α : Word k, ‖spaceJet α W x‖

def lowSize (k : ℕ) (W : Divergence.Field) (x : Point) : ℝ :=
  ∑ l ∈ Finset.range k, topSize l W x

theorem spaceJet_zero (α : Word 0) (W : Divergence.Field) : spaceJet α W = W := by
  unfold spaceJet
  rw [List.ofFn_zero,List.map_nil]
  rfl

theorem spaceJet_smooth (α : Word k) (hw : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (spaceJet α W) x := jet_smooth hw _

theorem topSize_nonneg (k : ℕ) (W : Divergence.Field) (x : Point) :
    0 ≤ topSize k W x := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem lowSize_nonneg (k : ℕ) (W : Divergence.Field) (x : Point) :
    0 ≤ lowSize k W x := Finset.sum_nonneg fun _ _ => topSize_nonneg _ _ _

theorem le_topSize (α : Word k) (W : Divergence.Field) (x : Point) :
    ‖spaceJet α W x‖ ≤ topSize k W x :=
  Finset.single_le_sum (f := fun a => ‖spaceJet a W x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ α)

theorem topSize_le_lowSize (hk : n < k) (W : Divergence.Field) (x : Point) :
    topSize n W x ≤ lowSize k W x :=
  Finset.single_le_sum (f := fun a => topSize a W x)
    (fun _ _ => topSize_nonneg _ _ _) (Finset.mem_range.mpr hk)

theorem norm_le_lowSize (hk : 0 < k) (W : Divergence.Field) (x : Point) :
    ‖W x‖ ≤ lowSize k W x := by
  have h := (le_topSize (k := 0) (fun _ => 0) W x).trans (topSize_le_lowSize hk W x)
  rwa [spaceJet_zero] at h

/-- Pointwise hypotheses for the estimate of order k. No bound on the
derivatives of U of order greater than (k+1)/2 is needed. The first
derivatives of the reference field carry both bounds. -/
structure JetInput (K : Set State) (k P : ℕ) (L : ℝ)
    (U V : Divergence.Field) (x : Point) (ε G : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  gnonneg : 0 ≤ G
  uK : U x ∈ K
  vK : V x ∈ K
  us : ContDiffAt ℝ ∞ U x
  vs : ContDiffAt ℝ ∞ V x
  eqU : ∀ᶠ y in 𝓝 x, SolvesAt U y
  eqV : ∀ᶠ y in 𝓝 x, SolvesAt V y
  gradU : SpatialBound U x G
  gradV : SpatialBound V x G
  reference : ∀ n, 1 ≤ n → n ≤ k+1 → ∀ α : Word n, ‖spaceJet α V x‖ ≤ L*(ε^P)⁻¹
  bootstrap : ∀ n, n ≤ (k+1)/2 → ∀ α : Word n, ‖spaceJet α (U-V) x‖ ≤ 1

namespace JetEstimate

theorem jet_sub (hu : ContDiffAt ℝ ∞ U x) (hv : ContDiffAt ℝ ∞ V x)
    (α : PressureWord.Word) :
    jet α (U-V) x = jet α U x - jet α V x := by
  have h := jet_linear hv (-(ContinuousLinearMap.id ℝ State)) α
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply] at h
  change jet α (fun y => U y - V y) x = _
  simp only [sub_eq_add_neg]
  rw [jet_add hu hv.neg,h]

theorem jet_three {f : Fin 3 → Divergence.Field}
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) x) (α : PressureWord.Word) :
    jet α (fun p => ∑ j, f j p) x = ∑ j, jet α (f j) x := by
  simp only [Fin.sum_univ_three]
  rw [jet_add ((hf 0).add (hf 1)) (hf 2), jet_add (hf 0) (hf 1)]

def comm (α : PressureWord.Word) (U : Divergence.Field) (j : Fin 3) (x : Point) :=
  terms 1 α (symbol j ∘ U) (step (some j) U) x

theorem one_equation (hu : ContDiffAt ℝ ∞ U x) (su : ∀ᶠ y in 𝓝 x, SolvesAt U y)
    (α : PressureWord.Word) :
    step none (jet α U) x + ∑ j : Fin 3,
      (symbol j (U x) (step (some j) (jet α U) x) + comm α U j x) = 0 := by
  let f (j : Fin 3) (y : Point) := symbol j (U y) (step (some j) U y)
  have hA (j) := (symbol_smooth j su.self_of_nhds.1).comp x hu
  have hf (j) : ContDiffAt ℝ ∞ (f j) x := (hA j).clm_apply (step_smooth hu _)
  have hs : ContDiffAt ℝ ∞ (fun y => ∑ j, f j y) x := by
    simp only [Fin.sum_univ_three]
    exact ((hf 0).add (hf 1)).add (hf 2)
  have he : (fun y => step none U y + ∑ j, f j y) =ᶠ[𝓝 x] (fun _ => (0:State)) :=
    su.mono fun _ h => h.2
  have hh := (jet_congr he α).self_of_nhds
  have hj (j) : jet α (f j) x =
      symbol j (U x) (step (some j) (jet α U) x) + comm α U j x := by
    refine (leibniz (hA j) (step_smooth hu (some j)) α).trans ?_
    rw [separate,commute hu]
    rfl
  simp only [jet_add (step_smooth hu none) hs,jet_three hf,commute hu,hj,jet_zero] at hh
  exact hh

/-- The last argument is the reference state in both source terms.
This puts the order k+1 spatial derivative entirely on V. -/
def source (α : PressureWord.Word) (U V : Divergence.Field) (j : Fin 3) (x : Point) :=
  comm α U j x + symbol j (U x) (jet (some j :: α) V x)

theorem plus_comm (hu : ContDiffAt ℝ ∞ U x) (su : ∀ᶠ y in 𝓝 x, SolvesAt U y)
    (α : PressureWord.Word) :
    step none (jet α U) x =
      -(∑ j : Fin 3, symbol j (U x) (step (some j) (jet α U) x))
      - ∑ j : Fin 3, comm α U j x := by
  have h := one_equation hu su α
  rw [Finset.sum_add_distrib] at h
  rw [eq_neg_of_add_eq_zero_left h]
  abel

theorem equation (hu : ContDiffAt ℝ ∞ U x) (hv : ContDiffAt ℝ ∞ V x)
    (su : ∀ᶠ y in 𝓝 x, SolvesAt U y) (sv : ∀ᶠ y in 𝓝 x, SolvesAt V y)
    (α : PressureWord.Word) :
    forcing U (jet α (U-V)) x =
      (∑ j : Fin 3, source α V V j x) - ∑ j : Fin 3, source α U V j x := by
  have he (i) : step i (jet α (U-V)) x =
      step i (jet α U) x - step i (jet α V) x := by
    have hsub : ContDiffAt ℝ ∞ (U-V) x := hu.sub hv
    rw [← commute hsub,← commute hu,← commute hv,← jet_cons,← jet_cons,← jet_cons]
    exact jet_sub hu hv _
  change step none (jet α (U-V)) x +
    ∑ j : Fin 3, symbol j (U x) (step (some j) (jet α (U-V)) x) = _
  simp only [he, plus_comm hu su, plus_comm hv sv, source, jet_cons, commute hv,
    map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

theorem spatial_split {ι : Type} [DecidableEq ι] {i : ι} {α a b : List ι} (hα : i ∉ α)
    (h : (a,b) ∈ Commutator.splits n α) : i ∉ a ∧ i ∉ b := by
  have e := Commutator.count_of_split h i
  replace e := e.trans (List.count_eq_zero.mpr hα)
  exact ⟨List.count_eq_zero.mp (by omega),List.count_eq_zero.mp (by omega)⟩

theorem spatial_word {α : PressureWord.Word} (hα : none ∉ α) :
    ∃ a : Word α.length, (List.ofFn a).map some = α := by
  let g (i : PressureWord.Index) : Fin 3 := i.getD 0
  refine ⟨g ∘ α.get,?_⟩
  rw [← List.map_ofFn,List.ofFn_get,List.map_map]
  apply List.map_congr_left (g := id) (l := α) _ |>.trans (List.map_id _)
  intro i hi
  cases i with
  | none => exact False.elim (hα hi)
  | some j => rfl

end JetEstimate
end MHDFourCusp.MHD.CartesianEnergy

