import CellStrong
import CellParts
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Weak spatial derivatives of a strong cell limit

The spatial jets converge in L² on the fixed cell. Pairing each word
with a scalar test and a continuous linear functional passes the smooth
integration by parts formula to the limit. For the empty word an almost
everywhere convergent subsequence identifies the same limit with the
prescribed pointwise trace.
-/
namespace Cusp.Reg
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pairing with an L² test is continuous in the L² norm. -/
theorem tendsto_l2_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : ℕ → Lp E 2 μ} {V : Lp E 2 μ} (limit : Tendsto U atTop (𝓝 V))
    (φ : E →L[ℝ] ℝ) {ψ : X → ℝ} (test : MemLp ψ 2 μ) :
    Tendsto (fun i => ∫ x, ψ x * φ (U i x) ∂μ) atTop (𝓝 (∫ x, ψ x * φ (V x) ∂μ)) := by
  let B : ℝ →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight φ
  let G := fun (W : Lp E 2 μ) (x : X) => B (ψ x) (W x)
  have integrable (W : Lp E 2 μ) : Integrable (G W) μ := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bilin (B · ·) ‖B‖₊ test (Lp.memLp W)
      (B.aestronglyMeasurable_comp₂ test.1 (Lp.memLp W).1)
      (Eventually.of_forall fun _ => B.le_opNorm₂ _ _)
  let C := (‖B‖₊ : ℝ≥0∞) * eLpNorm ψ 2 μ
  have finite : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top test.eLpNorm_ne_top
  have small := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U V).mp limit
  have major := ENNReal.Tendsto.const_mul small (Or.inr finite)
  rw [mul_zero] at major
  change Tendsto (fun i => ∫ x, G (U i) x ∂μ) atTop (𝓝 (∫ x, G V x ∂μ))
  refine tendsto_integral_of_L1' _ (integrable V) (Eventually.of_forall fun i => integrable (U i)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds major
    (fun _ => bot_le) ?_
  intro i
  have eq : G (U i) - G V = fun x => B (ψ x) ((⇑(U i) - ⇑V) x) := by
    funext x
    simp only [G,Pi.sub_apply,map_sub]
  change eLpNorm (G (U i) - G V) 1 μ ≤ C * eLpNorm (⇑(U i) - ⇑V) 2 μ
  rw [eq]
  exact eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) test.1
    ((Lp.memLp (U i)).1.sub (Lp.memLp V).1) (B · ·) ‖B‖₊
    (Eventually.of_forall fun _ => B.le_opNorm₂ _ _)

omit [NormedSpace ℝ E] in
/-- Pointwise convergence of representatives singles out the almost
everywhere value of the L² limit. -/
theorem l2_pointwise {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : ℕ → Lp E 2 μ} {V : Lp E 2 μ} (limit : Tendsto U atTop (𝓝 V))
    {u : ℕ → X → E} (reprs : ∀ i, ⇑(U i) =ᵐ[μ] u i) {v : X → E}
    (point : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (v x))) : ⇑V =ᵐ[μ] v := by
  obtain ⟨σ,mono,ae⟩ := (tendstoInMeasure_of_tendsto_Lp limit).exists_seq_tendsto_ae
  have same : ∀ᵐ x ∂μ, ∀ i, U i x = u i x := ae_all_iff.mpr reprs
  filter_upwards [ae,same] with x hx h
  exact tendsto_nhds_unique_of_eventuallyEq hx ((point x).comp mono.tendsto_atTop)
    (Eventually.of_forall fun i => h (σ i))

end Cusp.Reg

namespace Cusp.Reg
open Set Filter MeasureTheory Strip Chain
open scoped ContDiff Topology

variable {D : Type*} {E κ : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype κ] [DecidableEq κ] {n : ℕ}

def WeakRows (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n) (L : Point n →L[ℝ] D)
    (J : List κ → Lp E 2 (Cell.cellVolume lo up)) : Prop :=
  ∀ j : Fin (n+1), ∀ i : κ, L (Pi.single j 1) = e i → i ≠ t →
    ∀ α ∈ Cell.spatialWords t N, ∀ φ : E →L[ℝ] ℝ, ∀ ψ : Point n → ℝ,
    ContDiff ℝ 1 ψ → (∀ z ∈ Icc lo up, z j = lo j ∨ z j = up j → ψ z = 0) →
    (∫ z, ψ z.val * φ (J (α ++ [i]) z) ∂Cell.cellVolume lo up) +
    (∫ z, fderiv ℝ ψ z.val (Pi.single j 1) * φ (J α z) ∂Cell.cellVolume lo up) = 0

set_option maxHeartbeats 1800000 in
theorem weak_rows_of_jets (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (s : ℝ) (fᵢ : ℕ → D → E)
    (hf : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (J : List κ → Lp E 2 (Cell.cellVolume lo up))
    (conv : ∀ α ∈ Cell.spatialWords t (N+1),
      Tendsto (fun i => smoothJet e lo up o L s (fᵢ i) (hf i) α) atTop (𝓝 (J α)))
    (h : lo ≤ up) : WeakRows e t N lo up L J := by
  intro j i normal hi α hα φ ψ hψ zero
  obtain ⟨len,space⟩ := Cell.mem_spatialWords.mp hα
  have lower : α ∈ Cell.spatialWords t (N+1) :=
    Cell.mem_spatialWords.mpr ⟨len.trans (Nat.le_succ N),space⟩
  have higher : α ++ [i] ∈ Cell.spatialWords t (N+1) := by
    rw [Cell.mem_spatialWords,List.length_append,List.length_singleton,List.mem_append,
      List.mem_singleton]
    exact ⟨Nat.add_le_add_right len 1,not_or.mpr ⟨space,hi.symm⟩⟩
  have pair (β : List κ) (hβ : β ∈ Cell.spatialWords t (N+1)) (g : Icc lo up → ℝ)
      (hg : Continuous g) :
      Tendsto (fun k => ∫ z, g z * φ (mixed e β (fᵢ k) (liftCell lo up o L s z))
        ∂Cell.cellVolume lo up) atTop (𝓝 (∫ z, g z * φ (J β z) ∂Cell.cellVolume lo up)) := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    have test : MemLp g 2 (Cell.cellVolume lo up) :=
      MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun z => hC z (mem_univ _))
    apply (tendsto_l2_pair (conv β hβ) φ test).congr'
    refine Eventually.of_forall fun k => integral_congr_ae ?_
    filter_upwards [smoothJet_ae e lo up o L s (fᵢ k) (hf k) β] with z hz
    rw [hz]
  have first := pair _ higher (fun z => ψ z.val) (hψ.continuous.comp continuous_subtype_val)
  have second := pair _ lower (fun z => fderiv ℝ ψ z.val (Pi.single j 1))
    (((hψ.continuous_fderiv le_rfl).comp continuous_subtype_val).clm_apply continuous_const)
  refine tendsto_nhds_unique_of_eventuallyEq (first.add second) tendsto_const_nhds ?_
  exact Eventually.of_forall fun k =>
    cell_parts (σ := fun _ => i) (e := e) (L := L) h (o s) j normal α (hf k) φ ψ hψ zero

/-- The empty word represents the field. Appending any spatial letter
that agrees with a coordinate direction gives its weak derivative on
the cell, tested against each real continuous linear functional. -/
def WeakCell (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (s : ℝ) (F : D → E)
    (J : List κ → Lp E 2 (Cell.cellVolume lo up)) : Prop :=
  (⇑(J []) =ᵐ[Cell.cellVolume lo up] fun z => F (liftCell lo up o L s z)) ∧
  WeakRows e t N lo up L J

set_option maxHeartbeats 1800000 in
theorem weak_cell_of_jets (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (s : ℝ) (fᵢ : ℕ → D → E)
    (hf : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (J : List κ → Lp E 2 (Cell.cellVolume lo up))
    (conv : ∀ α ∈ Cell.spatialWords t (N+1),
      Tendsto (fun i => smoothJet e lo up o L s (fᵢ i) (hf i) α) atTop (𝓝 (J α)))
    (F : D → E)
    (point : ∀ z : Icc lo up, Tendsto (fun i => fᵢ i (liftCell lo up o L s z)) atTop
      (𝓝 (F (liftCell lo up o L s z)))) (h : lo ≤ up) :
    WeakCell e t N lo up o L s F J := by
  constructor
  · have empty : [] ∈ Cell.spatialWords t (N+1) := by simp [Cell.mem_spatialWords]
    exact l2_pointwise (conv [] empty)
      (fun i => smoothJet_ae e lo up o L s (fᵢ i) (hf i) []) point
  exact weak_rows_of_jets e t N lo up o L s fᵢ hf J conv h

theorem weak_cell [CompleteSpace E] (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (s : ℝ) (fᵢ : ℕ → D → E) (base : D → E)
    (hf : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (hb : ContDiff ℝ ∞ base) {B : ℝ}
    (bound : ∀ i, mass e t N lo up o L (fᵢ i) base s ≤ B)
    (cau : ∀ ζ : ℝ, 0 < ζ → ∃ h : ℕ, ∀ i ≥ h, ∀ j ≥ h,
      mass e t N lo up o L (fᵢ i) (fᵢ j) s ≤ ζ)
    (F : D → E)
    (point : ∀ z : Icc lo up, Tendsto (fun i => fᵢ i (liftCell lo up o L s z)) atTop
      (𝓝 (F (liftCell lo up o L s z)))) (h : lo ≤ up) :
    ∃ J : List κ → Lp E 2 (Cell.cellVolume lo up),
      (∀ α ∈ Cell.spatialWords t (N+1),
        Tendsto (fun i => smoothJet e lo up o L s (fᵢ i) (hf i) α) atTop (𝓝 (J α))) ∧
      (∑ α ∈ Cell.spatialWords t (N+1), ‖J α - smoothJet e lo up o L s base hb α‖^2) ≤ B ∧
      WeakCell e t N lo up o L s F J := by
  obtain ⟨J,conv,total⟩ := strong_cell e t N lo up o L s fᵢ base hf hb bound cau
  exact ⟨J,conv,total,weak_cell_of_jets e t N lo up o L s fᵢ hf J conv F point h⟩

end Cusp.Reg
