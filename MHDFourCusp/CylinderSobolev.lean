import MHDFourCusp.CylinderExhaustion
import RayEmbedding

/-!
# Pointwise bounds on the cylinder

At each point translate the same box in the longitudinal direction. Its
transverse faces stay fixed. The cell estimate therefore controls the
boundary values as well, without a periodicity assumption on the field.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set MeasureTheory
open scoped ContDiff

def spatialAxis (i : Fin 3) : Space := Pi.single i 1

/-- Take the spatial derivatives in the order given by the list. -/
abbrev cylinderJet (α : List (Fin 3)) (f : Space → State) :=
  Chain.mixed spatialAxis α f

private def shift (z : Space) : Space := Pi.single 0 (z 0)

private theorem shift_cell (z : Space) (hz : z ∈ cylinder) : z - shift z ∈ cell 1 := by
  rw [mem_cell]
  exact ⟨by simp [shift], fun i => by simpa [shift] using hz i⟩

private theorem shift_integral (z : Space) (g : Space → ℝ)
    (hg : IntegrableOn g cylinder) (hn : ∀ x, 0 ≤ g x) :
    (∫ y, g (shift z + y.val) ∂Cell.cellVolume (bottom 1) (top 1)) ≤
      ∫ x in cylinder, g x := by
  have sub : (fun x => shift z + x) '' cell 1 ⊆ cylinder := by
    rintro _ ⟨x, hx, rfl⟩ i
    simpa [shift] using cell_subset 1 hx i
  have tr := (measurePreserving_add_left volume (shift z)).setIntegral_image_emb
    (MeasurableEquiv.addLeft (shift z)).measurableEmbedding g (Icc (bottom 1) (top 1))
  unfold Cell.cellVolume
  rw [integral_subtype_comap measurableSet_Icc (fun x => g (shift z + x)), ← tr]
  exact setIntegral_mono_set hg (ae_of_all _ hn) sub.eventuallyLE

-- The upstream estimate expects an extra index for the time direction.
-- It only sums over lists which omit this index.
private def index (i : Option (Fin 3)) : Fin 3 := i.getD 0

private theorem recode (α : List (Option (Fin 3))) (f : Space → State) :
    Chain.mixed (spatialAxis ∘ index) α f = cylinderJet (α.map index) f := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    rw [Chain.mixed_cons, List.map_cons]
    exact ih _

/-- A single constant works on the entire cylinder. In dimension three
the required spatial derivatives have order at most two. -/
theorem cylinder_sobolev :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space → State) (M : ℝ), ContDiff ℝ ∞ f →
      (∀ α : List (Fin 3), α.length ≤ 2 →
        IntegrableOn (fun x => ‖cylinderJet α f x‖^2) cylinder ∧
          (∫ x in cylinder, ‖cylinderJet α f x‖^2) ≤ M) →
      ∀ z ∈ cylinder, ‖f z‖^2 ≤ C * M := by
  have sides : ∀ i, bottom 1 i < top 1 i := by
    intro i
    cases i using Fin.cases with
    | zero => norm_num
    | succ j => rw [bottom_y, top_y]; positivity
  obtain ⟨B, hB, embed⟩ := Cell.cell_embedding (F := State) (n := 2) sides
    (ContinuousLinearMap.id ℝ Space) (spatialAxis ∘ index) none some
    (fun _ => Option.some_ne_none _) (fun _ => rfl) 3 le_rfl
  let W := Cell.spatialWords (none : Option (Fin 3)) (Weights.sob 3)
  refine ⟨(B * W.card)^2 + 1, by positivity, ?_⟩
  intro f M hf bound z hz
  have hM : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans (bound [] (by simp)).2
  have localBound (α : List (Option (Fin 3))) (hα : α ∈ W) :
      Exchange.size (Cell.cellVolume (bottom 1) (top 1)) 1
        (fun y => Chain.mixed (spatialAxis ∘ index) α f (shift z + y.val)) ≤
          Real.sqrt M := by
    have hlen : α.length ≤ 2 := (Cell.mem_spatialWords.mp hα).1
    obtain ⟨hi, hm⟩ := bound (α.map index) (by simpa using hlen)
    simp only [Exchange.size, Pi.one_apply, one_mul, recode]
    exact Real.sqrt_le_sqrt ((shift_integral z _ hi (fun _ => sq_nonneg _)).trans hm)
  have sumBound := Finset.sum_le_sum (s := W) (g := fun _ => Real.sqrt M) localBound
  rw [Finset.sum_const, nsmul_eq_mul] at sumBound
  have point := embed (shift z) f hf ⟨z - shift z, shift_cell z hz⟩
  simp only [ContinuousLinearMap.id_apply, add_sub_cancel] at point
  calc
    ‖f z‖^2 ≤ (B * (W.card * Real.sqrt M))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (point.trans (mul_le_mul_of_nonneg_left sumBound hB)) 2
    _ = (B * W.card)^2 * M := by rw [← mul_assoc, mul_pow, Real.sq_sqrt hM]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM

/-- Version indexed by words of a fixed length. -/
theorem cylinder_sobolev_word :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space → State) (M : ℝ), ContDiff ℝ ∞ f →
      (∀ k : ℕ, k ≤ 2 → ∀ α : Fin k → Fin 3,
        IntegrableOn (fun x => ‖cylinderJet (List.ofFn α) f x‖^2) cylinder ∧
          (∫ x in cylinder, ‖cylinderJet (List.ofFn α) f x‖^2) ≤ M) →
      ∀ z ∈ cylinder, ‖f z‖^2 ≤ C * M := by
  obtain ⟨C, hC, embed⟩ := cylinder_sobolev
  refine ⟨C, hC, fun f M hf bound => embed f M hf ?_⟩
  intro α hα
  simpa only [List.ofFn_get] using bound α.length hα α.get

end MHDFourCusp.MHD.CartesianEnergy
