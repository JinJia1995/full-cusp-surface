import SmoothLift

/-!
# Indexing the spatial Sobolev sum

The time direction is encoded by `none`. Each purely spatial word is
therefore the image of a unique list of spatial indices under
`List.map some`. This correspondence preserves order and length,
including the empty word for the field itself.
-/
namespace Cusp.Cartesian

theorem spatial_sum (n N : ℕ) (F : List (Fin (n+1)) → ℝ) :
    (∑ β ∈ Cell.spatialWords (none : Index n) N, F (β.filterMap id)) =
      ∑ α ∈ StripNorm.words (Fin (n+1)) N, F α := by
  symm
  refine Finset.sum_bij (fun α _ => α.map some) ?_ ?_ ?_ ?_
  · intro α hα
    simp [Cell.mem_spatialWords,StripNorm.mem_words.mp hα]
  · intro α _ γ _ eq
    exact List.map_injective_iff.mpr (Option.some_injective _) eq
  · intro β hβ
    obtain ⟨α,len,eq⟩ := spatial_letters N β hβ
    exact ⟨α,StripNorm.mem_words.mpr len,eq.symm⟩
  · intro α _
    simp only [List.filterMap_map,Function.id_comp,List.filterMap_some]

end Cusp.Cartesian
