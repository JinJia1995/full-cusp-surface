import MHDFourCusp.PressureEmbeddingCell
import Embedding

/-!
# Spatial H² embedding on the closed pressure box

The ambient function may be any ordered derivative of the packed
chart. Only its derivatives in the three spatial directions enter.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Box Space event)
open scoped ContDiff

def integral (b : Box) (f : Point → Q) (t : ℝ) :=
  ∫ z in Icc b.lo b.hi, ‖f (event t z)‖^2

def Embeds (b : Box) (C : ℝ) : Prop :=
  ∀ {t : ℝ} {f : Point → Q} {A : ℝ},
    (∀ z ∈ Icc b.lo b.hi, ContDiffAt ℝ ∞ f (event t z)) →
    (∀ α : Word, α.length ≤ 2 → none ∉ α → integral b (jet α f) t ≤ A) →
    ∀ z ∈ Icc b.lo b.hi, ‖f (event t z)‖ ≤ C * Real.sqrt A

variable {b : Box} {t A C : ℝ} {z : Space} {f : Point → Q} {F : Space → Q}

theorem continuous_slice (hf : ∀ y ∈ Icc b.lo b.hi, ContDiffAt ℝ ∞ f (event t y)) :
    ContinuousOn (fun y => f (event t y)) (Icc b.lo b.hi) := by
  have he : Continuous (event t) := continuous_const.add (Cartesian.spatial 2).continuous
  exact fun y hy => ((hf y hy).continuousAt.comp (x := y) he.continuousAt).continuousWithinAt

theorem square_integrable (hf : ∀ y ∈ Icc b.lo b.hi, ContDiffAt ℝ ∞ f (event t y)) :
    IntegrableOn (fun y => ‖f (event t y)‖^2) (Icc b.lo b.hi) :=
  ((continuous_slice hf).norm.pow 2).integrableOn_Icc

theorem shifted_word (hf : ∀ y ∈ Icc b.lo b.hi, ContDiffAt ℝ ∞ f (event t y))
    (hz : z ∈ inside b)
    (he : ∀ y ∈ Icc b.lo (mid b), F =ᶠ[𝓝 (offset b z + y)] f ∘ event t)
    {α : Word} (ht : none ∉ α) (ha : integral b (jet α f) t ≤ A) :
    Exchange.size (Cell.cellVolume b.lo (mid b)) 1
      (fun y => Chain.mixed axis α F (offset b z + y.val)) ≤ Real.sqrt A := by
  let g (y : Space) := ‖jet α f (event t y)‖^2
  have hi := square_integrable (fun y hy => jet_smooth (hf y hy) α)
  have hh := shift_integral hz g hi (fun _ => sq_nonneg _)
  apply Real.sqrt_le_sqrt
  refine le_trans (le_of_eq ?_) (hh.trans ha)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hy := inside_subset b (offset_sub hz ⟨y.val,y.property,rfl⟩)
  simp only [Pi.one_apply,one_mul,g,(Germ.mixed_eventuallyEq axis α
    (he y y.property)).self_of_nhds,spatial_word (hf _ hy) α ht]

/-- Only the three side lengths are fixed. The interior extension
may depend on the point, time, and given function. -/
theorem embedding (hw : b.lo 0 < b.hi 0) : ∃ C : ℝ, 0 ≤ C ∧ Embeds b C := by
  obtain ⟨B,hB,embed⟩ := Cell.cell_embedding (F := Q) (n := 2) (mid_sides hw)
    (ContinuousLinearMap.id ℝ Space) axis none some
    (fun _ => Option.some_ne_none _) (fun _ => rfl) 3 le_rfl
  let W := Cell.spatialWords (none : Index) (Weights.sob 3)
  refine ⟨B * W.card,mul_nonneg hB (Nat.cast_nonneg _),?_⟩
  intro t f A hf ha z hz
  have hC : ContinuousOn (fun y => ‖f (event t y)‖) (closure (inside b)) :=
    (continuous_slice hf).norm.mono (closure_minimal (inside_subset b) isClosed_Icc)
  refine le_on_closure ?_ hC (continuousOn_const (c := B * W.card * Real.sqrt A))
    (inside_closure hw hz)
  intro x hx
  obtain ⟨F,hF,he⟩ := extend hf hx
  have hs (α : Word) (hα : α ∈ W) :
      Exchange.size (Cell.cellVolume b.lo (mid b)) 1
        (fun y => Chain.mixed axis α F (offset b x + y.val)) ≤ Real.sqrt A := by
    obtain ⟨hn,ht⟩ := Cell.mem_spatialWords.mp hα
    exact shifted_word hf hx he ht (ha α hn ht)
  have hh := Finset.sum_le_sum (s := W) (g := fun _ => Real.sqrt A) hs
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  have hp := embed (offset b x) F hF ⟨x - offset b x,offset_mem hx⟩
  have he' := (he _ (offset_mem hx)).self_of_nhds
  simp only [ContinuousLinearMap.id_apply,add_sub_cancel,Function.comp_apply] at he' hp
  rw [he'] at hp
  rw [mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left hh hB)

theorem Embeds.word (hc : Embeds b C) (hf : ∀ y ∈ Icc b.lo b.hi, ContDiffAt ℝ ∞ f (event t y))
    (β : Word) (ha : ∀ α : Word, α.length ≤ 2 → none ∉ α → integral b (jet (β ++ α) f) t ≤ A)
    (hz : z ∈ Icc b.lo b.hi) : ‖jet β f (event t z)‖ ≤ C * Real.sqrt A := by
  refine hc (fun y hy => jet_smooth (hf y hy) β) ?_ z hz
  intro α hα ht
  simpa only [jet,Embedding.mixed_append] using ha α hα ht

end MHDFourCusp.MHD.PressureWord.Sobolev
end
