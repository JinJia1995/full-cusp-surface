import MHDFourCusp.OrderRanks
import MHDFourCusp.OrderSurfaces

/-!
# From a positive separation to the strict permutation and its first family
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Cusp.FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData)
open Comparison (Expansion)
variable {I : Family → Set ℝ} {a α σ : Family → ℝ} {l : Layout I a}
    {s : Schedule} {ε δ C : ℝ} {T X : SurfaceData} {i j : Family}

variable {t : ℝ} {r : Rank}

theorem SurfaceOrder.ranked (h : SurfaceOrder C ε (delta r α) a α σ T X t)
    (ho : Strict r α) (o : r i < r j) :
    ∃ y z, (∀ w, T i w ≤ T i y) ∧ (∀ w, T j z ≤ T j w) ∧
      delta r α/(2*ε) ≤ T j z-T i y ∧
      |(T j z-T i y) - ((α j-α i)/ε+σ j-σ i)| ≤ 2*C*ε :=
  h.extrema i j (ho.gap o)

theorem SurfaceOrder.ranked_iff (h : SurfaceOrder C ε (delta r α) a α σ T X t)
    (ho : Strict r α) (he : 0 < ε) :
    r i < r j ↔ ∀ y z, T i y < T j z := by
  have f (u v : Family) (o : r u < r v) (y z : Angles) : T u y < T v z := by
    have hl := ho.gap o
    exact sub_pos.mp ((div_pos (ho.delta_pos.trans_le hl) (by positivity)).trans
      (h.times u v hl y z))
  refine ⟨f i j,?_⟩
  intro hall
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with lt|eq
  · exact (hall 0 0).asymm (f j i lt 0 0)
  · obtain rfl := r.injective eq
    exact (lt_irrefl _) (hall 0 0)

theorem SurfaceOrder.ranked_first (h : SurfaceOrder C ε (delta r α) a α σ T X t)
    (ho : Strict r α) {y : Angles} (e : t = T i y) : r i = 0 := by
  by_contra hn
  have first : r (r.symm 0) < r i := by rw [r.apply_symm_apply]; omega
  exact (not_le.mpr (h.first i y e (r.symm 0))) (ho.gap first)

theorem SurfaceOrder.grid_gap (h : SurfaceOrder C ε (1/30) a (grid r) σ T X t)
    (o : r i < r j) :
    ∃ y z, (∀ w, T i w ≤ T i y) ∧ (∀ w, T j z ≤ T j w) ∧
      1/(60*ε) ≤ T j z-T i y := by
  rw [← grid_delta r] at h
  obtain ⟨y,z,hi,hj,le,_⟩ := h.ranked (grid_strict r) o
  rw [grid_delta, show (1:ℝ)/30/(2*ε) = 1/(60*ε) by ring] at le
  exact ⟨y,z,hi,hj,le⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.ranked
#print axioms MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.ranked_iff
#print axioms MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.ranked_first
#print axioms MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.grid_gap
