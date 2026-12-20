import Frame
import Germ

/-!
# Removing the plane reference from the differentiated state

The plane has H = (V,W) = 0 on a neighborhood of each slice point.
Projecting before differentiation therefore removes the reference
without imposing any condition on its spacing.
-/
namespace Cusp.NormalRows
open Frame Chain Filter
open scoped ContDiff Topology

variable {ι κ D E : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mixed_plane (e : κ → D) (α : List κ) {u v : D → Q ι E} {x : D}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ᶠ z in 𝓝 x, H ι E (v z) = 0) :
    H ι E (mixed e α (u - v) x) = mixed e α (H ι E ∘ u) x := by
  have he : H ι E ∘ (u - v) =ᶠ[𝓝 x] H ι E ∘ u := by
    filter_upwards [hp] with z hz
    rw [Function.comp_apply, Pi.sub_apply, map_sub, hz, sub_zero]
    rfl
  refine Eq.trans ?_ (Germ.mixed_eventuallyEq e α he).eq_of_nhds
  have hd : ContDiff ℝ ∞ (u - v) := hu.sub hv
  rw [mixed_slots e α hd, mixed_slots e α ((H ι E).contDiff.comp hd),
    (H ι E).iteratedFDeriv_comp_left
      (contDiff_infty.mp hd α.length).contDiffAt (i := α.length) le_rfl]
  rfl

/-- Apply the label derivative first and then the remaining word.
In the normal estimate i is a member of α, so this leaves order |α|. -/
theorem shift_plane [DecidableEq κ] (e : κ → D) (α : List κ) (i a : κ)
    {u v : D → Q ι E} {x : D} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hp : ∀ᶠ z in 𝓝 x, H ι E (v z) = 0) :
    H ι E (mixed e (Exchange.shift i a α) (u - v) x) =
      mixed e (α.erase i) (directional e a (H ι E ∘ u)) x := by
  rw [mixed_plane e _ hu hv hp, Exchange.shift, mixed_cons]

end Cusp.NormalRows
