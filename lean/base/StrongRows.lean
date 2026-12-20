import StrongWeak
import StrongHilbert
import StrongSeparate
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Identification of the highest weak derivatives on a cell

Fix one time. All derivatives through order N converge strongly, and the
derivatives of order N+1 have a uniform L² bound. We use the same filter
for every spatial word. Each projected integration by parts identity
then passes to the limit, including the identities that contain a word
of length N+1. Uniqueness of the scalar limits preserves the lower rows.
-/
namespace Cusp.Reg
open Set Filter MeasureTheory Strip Chain
open scoped ContDiff Topology

/-- Testing against a scalar function and a linear functional on the state
space is a continuous linear operation on L². -/
theorem weak_l2_pair {X E : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {u : ι → Lp E 2 μ} {v : Lp E 2 μ} {l : Filter ι}
    (limit : ∀ χ : Lp E 2 μ →L[ℝ] ℝ, Tendsto (fun i => χ (u i)) l (𝓝 (χ v)))
    (φ : E →L[ℝ] ℝ) {ψ : X → ℝ} (test : MemLp ψ 2 μ) :
    Tendsto (fun i => ∫ z, ψ z * φ (u i z) ∂μ) l (𝓝 (∫ z, ψ z * φ (v z) ∂μ)) := by
  let χ := (innerSL ℝ (test.toLp ψ)).comp (φ.compLpL 2 μ)
  have rep (W : Lp E 2 μ) : χ W = ∫ z, ψ z * φ (W z) ∂μ := by
    unfold χ
    rw [ContinuousLinearMap.comp_apply,innerSL_apply,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [test.coeFn_toLp,φ.coeFn_compLpL W] with z hz hφ
    rw [hz,hφ,RCLike.inner_apply,starRingEnd_apply,star_trivial,mul_comm]
  simpa only [rep] using limit χ

variable {D : Type*} {E κ : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [Fintype κ] [DecidableEq κ] {n : ℕ}

set_option maxHeartbeats 2000000 in
theorem weak_rows_of_tests [NormedSpace ℝ E] (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (s : ℝ) (V : ℕ → D → E)
    (sm : ∀ i, ContDiff ℝ ∞ (V i)) (h : lo ≤ up)
    (J : List κ → Lp E 2 (Cell.cellVolume lo up)) {l : Filter ℕ} [l.NeBot]
    (conv : ∀ α ∈ Cell.spatialWords t (N+1), ∀ χ : Lp E 2 (Cell.cellVolume lo up) →L[ℝ] ℝ,
      Tendsto (fun i => χ (smoothJet e lo up o L s (V i) (sm i) α)) l (𝓝 (χ (J α)))) :
    WeakRows e t N lo up L J := by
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
      Tendsto (fun k => ∫ z, g z * φ (mixed e β (V k) (liftCell lo up o L s z))
        ∂Cell.cellVolume lo up) l (𝓝 (∫ z, g z * φ (J β z) ∂Cell.cellVolume lo up)) := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    have test : MemLp g 2 (Cell.cellVolume lo up) :=
      MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun z => hC z (mem_univ _))
    apply (weak_l2_pair (conv β hβ) φ test).congr'
    refine Eventually.of_forall fun k => integral_congr_ae ?_
    filter_upwards [smoothJet_ae e lo up o L s (V k) (sm k) β] with z hz
    rw [hz]
  have first := pair _ higher (fun z => ψ z.val) (hψ.continuous.comp continuous_subtype_val)
  have second := pair _ lower (fun z => fderiv ℝ ψ z.val (Pi.single j 1))
    (((hψ.continuous_fderiv le_rfl).comp continuous_subtype_val).clm_apply continuous_const)
  refine tendsto_nhds_unique_of_eventuallyEq (first.add second) tendsto_const_nhds ?_
  exact Eventually.of_forall fun k =>
    cell_parts (σ := fun _ => i) (e := e) (L := L) h (o s) j normal α (sm k) φ ψ hψ zero

set_option maxHeartbeats 2000000 in
theorem complete_weak_cell [InnerProductSpace ℝ E] [CompleteSpace E]
    (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (s : ℝ) (V : ℕ → D → E)
    (sm : ∀ i, ContDiff ℝ ∞ (V i)) (h : lo ≤ up) (F : D → E)
    (J : List κ → Lp E 2 (Cell.cellVolume lo up)) (hN : 1 ≤ N)
    (weak : WeakCell e t (N-1) lo up o L s F J)
    (conv : ∀ α ∈ Cell.spatialWords t N,
      Tendsto (fun i => smoothJet e lo up o L s (V i) (sm i) α) atTop (𝓝 (J α)))
    {B : ℝ} (bound : ∀ᶠ i in atTop, ∀ α ∈ Cell.spatialWords t (N+1),
      ‖smoothJet e lo up o L s (V i) (sm i) α‖ ≤ B) :
    ∃ J' : List κ → Lp E 2 (Cell.cellVolume lo up),
      WeakCell e t N lo up o L s F J' ∧ (∀ α ∈ Cell.spatialWords t N, J' α = J α) ∧
      (∀ α ∈ Cell.spatialWords t (N+1), ‖J' α‖ ≤ B) ∧
      ∀ α ∈ Cell.spatialWords t (N+1), InSmoothClosure lo up (J' α) := by
  let μ := Cell.cellVolume lo up
  let U := fun α i => smoothJet e lo up o L s (V i) (sm i) α
  let W := Cell.spatialWords t (N+1)
  let S := Cell.spatialWords t N
  have sub : S ⊆ W := by
    intro α hα
    obtain ⟨len,space⟩ := Cell.mem_spatialWords.mp hα
    exact Cell.mem_spatialWords.mpr ⟨len.trans (Nat.le_succ N),space⟩
  let l := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
  have each (α) (hα : α ∈ W) :
      ∃ v : Lp E 2 μ, ‖v‖ ≤ B ∧ ∀ χ : Lp E 2 μ →L[ℝ] ℝ,
        Tendsto (fun i => χ (U α i)) l (𝓝 (χ v)) :=
    bounded_weak_limit (U α) (bound.mono fun _ hi => hi α hα)
  choose! J' norms limits using each
  have agree (α) (hα : α ∈ S) : J' α = J α := by
    refine ext_inner_left ℝ fun v => ?_
    have eq := (innerSL ℝ v).continuous.continuousAt.tendsto.comp (conv α hα)
    exact tendsto_nhds_unique (limits α (sub hα) (innerSL ℝ v))
      (eq.mono_left (Ultrafilter.of_le _))
  refine ⟨J',⟨?_,weak_rows_of_tests e t N lo up o L s V sm h J' (l := l) limits⟩,agree,norms,?_⟩
  · have empty : [] ∈ S := Cell.mem_spatialWords.mpr ⟨(Nat.zero_le 1).trans hN,by simp⟩
    rw [agree [] empty]
    exact weak.1
  · intro α hα
    exact InSmoothClosure.limit (u := U α) (l := l)
      (Eventually.of_forall fun i => inSmoothClosure_jet e lo up o L s (V i) (sm i) α)
      (limits α hα)

end Cusp.Reg
