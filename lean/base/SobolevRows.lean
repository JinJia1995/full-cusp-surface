import SobolevData
import SmoothLift
import WeakCellLp

/-!
# The spatial derivatives of the perturbed initial trace

The spacetime alphabet uses none for time and some j for the spatial
coordinate j. Every word in the initial mass contains only spatial
letters. On these words the L² derivative is the sum of the smooth
background derivative and the restriction of the given weak derivative.
Subtracting the background thus recovers the perturbation energy exactly.
-/
namespace Cusp.Cartesian
open Set MeasureTheory Strip
open scoped ContDiff
noncomputable section

variable {n N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {period : Fin n → ℝ} {P D₀ : ℝ} {J : List (Fin (n+1)) → Point n → E}

namespace WeakPerturbation

def rows (data : WeakPerturbation N period P D₀ J)
    (a b : Point n) (f : ℝ → E) (hf : ContDiff ℝ ∞ f) (β : List (Index n)) :
    Lp E 2 (Cell.cellVolume a b) :=
  Reg.smoothJet e a b (SimpleWave.Axes.origin e none) (spatial n) 0
    (f ∘ longitudinal n) (hf.comp (longitudinal n).contDiff) β +
    if h : (β.filterMap id).length ≤ N+1 then
      cellRow a b (J (β.filterMap id)) (data.square _ h _ isCompact_Icc)
    else 0

theorem rows_map (data : WeakPerturbation N period P D₀ J)
    (a b : Point n) (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (α : List (Fin (n+1))) (hα : α.length ≤ N+1) :
    data.rows a b f hf (α.map some) =
      Reg.smoothJet e a b (SimpleWave.Axes.origin e none) (spatial n) 0
        (f ∘ longitudinal n) (hf.comp (longitudinal n).contDiff) (α.map some) +
      cellRow a b (J α) (data.square α hα _ isCompact_Icc) := by
  simp only [rows,List.filterMap_map,Function.id_comp,List.filterMap_some,dif_pos hα]

theorem energy (data : WeakPerturbation N period P D₀ J)
    (a b : Point n) (f : ℝ → E) (hf : ContDiff ℝ ∞ f) :
    (∑ β ∈ Cell.spatialWords (none : Index n) (N+1),
      ‖data.rows a b f hf β - Reg.smoothJet e a b (SimpleWave.Axes.origin e none)
        (spatial n) 0 (f ∘ longitudinal n) (hf.comp (longitudinal n).contDiff) β‖^2) =
      ∑ β ∈ Cell.spatialWords (none : Index n) (N+1), ∫ x in Icc a b, ‖J (β.filterMap id) x‖^2 := by
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain ⟨α,hα,rfl⟩ := spatial_letters (N+1) β hβ
  rw [data.rows_map a b f hf α hα,add_sub_cancel_left,cellRow_norm_sq,
    List.filterMap_map,Function.id_comp,List.filterMap_some]

theorem trace (data : WeakPerturbation N period P D₀ J)
    (a b : Point n) (f : ℝ → E) (hf : ContDiff ℝ ∞ f) :
    ⇑(data.rows a b f hf []) =ᵐ[Cell.cellVolume a b] fun z => f (z.val 0) + J [] z.val := by
  have empty := data.rows_map a b f hf [] (Nat.zero_le _)
  rw [List.map_nil] at empty
  rw [empty]
  refine (Lp.coeFn_add _ _).trans ?_
  have base := Reg.smoothJet_ae e a b (SimpleWave.Axes.origin e none) (spatial n) 0
    (f ∘ longitudinal n) (hf.comp (longitudinal n).contDiff) []
  have perturb := cellRow_ae a b (J []) (data.square [] (Nat.zero_le _) _ isCompact_Icc)
  refine (base.add perturb).trans (Filter.Eventually.of_forall ?_)
  intro z
  change f (longitudinal n (Reg.liftCell a b (SimpleWave.Axes.origin e none)
    (spatial n) 0 z)) + J [] z.val = _
  simp only [Reg.liftCell,SimpleWave.Axes.origin,zero_smul,zero_add]
  rfl

end WeakPerturbation
end
end Cusp.Cartesian
