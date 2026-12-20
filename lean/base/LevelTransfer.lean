import LevelCell
import LevelStability

/-!
# Transferring reference inequalities to all fibers in a closed strip

The initial mass threshold is uniform in both solutions and in the
choice of label interval. The argument is pointwise on the parameter
set K, so K may include the first and last times of the comparison.
No larger open strip is used in this estimate.
-/
namespace Cusp.Reg
open FromGraph Normal Strip Set

variable {D ι : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n J N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {B : ℝ} {k : Fin (n+1)} {R : Region e t o L E J N B}

/- The first two conclusions are exactly the endpoint inequalities
and slope condition of Bracket, here on the original set K. The last
one retains the displacement estimate for the two selected roots. -/
set_option maxHeartbeats 1500000 in
theorem MovingRegion.level_transfer (P : MovingRegion R k) (b : Symbols ι E)
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R k U V →
    mass e t N R.lo R.up o L U V R.start ≤ δ →
    ∀ (a : κ), a ≠ t → ∀ (θ l : D →L[ℝ] ℝ) (U₀ : E) (lo hi : D → ℝ) (K : Set (ℝ × ℝ)),
    (∀ x, (θ x,l x) ∈ K →
      θ x ∈ Icc R.start R.stop ∧ lo x ≤ hi x ∧
      (∀ r ∈ Icc (lo x) (hi x), ∃ z ∈ Icc (P.d.left (θ x)) (P.d.right (θ x)),
        ∃ Δ : D, o (θ x) + L z + Δ = x + (r-l x) • e a ∧
          Function.Periodic U Δ ∧ Function.Periodic V Δ) ∧
      (∀ r ∈ Icc (lo x) (hi x), c ≤ branchSlope e a l b V x r) ∧
      branchLabel e a l b U₀ V x (lo x) + ε ≤ l x ∧
      l x ≤ branchLabel e a l b U₀ V x (hi x) - ε) →
    (∀ x, (θ x,l x) ∈ K → lo x ≤ hi x ∧
      branchLabel e a l b U₀ U x (lo x) < l x ∧ l x < branchLabel e a l b U₀ U x (hi x)) ∧
    (∀ x, (θ x,l x) ∈ K → ∀ r ∈ Icc (lo x) (hi x), 0 < branchSlope e a l b U x r) ∧
    ∀ x, (θ x,l x) ∈ K → ∃ u v,
      InnerRoot (branchLabel e a l b U₀ U x) (lo x) (hi x) (l x) u ∧
      InnerRoot (branchLabel e a l b U₀ V x) (lo x) (hi x) (l x) v ∧ |u-v| ≤ ε/c := by
  obtain ⟨δ,hd,stable⟩ := P.level_stability_periodic b hc he
  refine ⟨δ,hd,?_⟩
  intro U V sol init a ha θ l U₀ lo hi K data
  have step (x : D) (hx : (θ x,l x) ∈ K) :=
    stable U V sol init (θ x) (data x hx).1 a ha l U₀ x (lo x) (hi x)
      (data x hx).2.1 (data x hx).2.2.1 (data x hx).2.2.2.1
      (data x hx).2.2.2.2.1 (data x hx).2.2.2.2.2
  refine ⟨?_,?_,fun x hx => (step x hx).2.2.2⟩
  · intro x hx
    obtain ⟨_,left,right,_⟩ := step x hx
    exact ⟨(data x hx).2.1,left,right⟩
  · exact fun x hx r hr => (half_pos hc).trans_le ((step x hx).1 r hr)

end Cusp.Reg

namespace Cusp.FromGraph
open Normal Set Filter
open scoped ContDiff Topology

variable {D E ι κ : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {a : κ} {l θ : D →L[ℝ] ℝ} {b : Symbols ι E}
  {U₀ : E} {U V : D → E} {period : ι → D} {lo hi ψ : D → ℝ}
  {B K : Set (ℝ × ℝ)} {c ε : ℝ}

/-- Once the strict conditions extend to an open neighborhood, the
smooth periodic inverse agrees on K with the roots from level_transfer.
The reference inverse only needs to solve its equation on K. -/
theorem Bracket.select_with_reference (h : Bracket e a θ l b U₀ U period lo hi B)
    (hK : IsCompact K) (sub : K ⊆ B)
    (ref : ∀ x, (θ x,l x) ∈ K → ψ x ∈ Icc (lo x) (hi x) ∧
      branchLabel e a l b U₀ V x (ψ x) = l x)
    (roots : ∀ x, (θ x,l x) ∈ K → ∃ u v,
      InnerRoot (branchLabel e a l b U₀ U x) (lo x) (hi x) (l x) u ∧
      InnerRoot (branchLabel e a l b U₀ V x) (lo x) (hi x) (l x) v ∧ |u-v| ≤ ε/c) :
    ∃ Φ : D → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ i, Function.Periodic Φ (period i)) ∧
      ∀ x, (θ x,l x) ∈ K →
        (∀ᶠ z in 𝓝 x, InnerRoot (branchLabel e a l b U₀ U z) (lo z) (hi z) (l z) (Φ z)) ∧
        |Φ x - ψ x| ≤ ε/c := by
  obtain ⟨Φ,smooth,per,near⟩ := h.select hK sub
  refine ⟨Φ,smooth,per,?_⟩
  intro x hx
  obtain ⟨u,v,hu,hv,d⟩ := roots x hx
  have live := (near x hx).self_of_nhds
  have actual := hu.2.2 (Φ x) (Ioo_subset_Icc_self live.1) live.2.1
  have reference := hv.2.2 (ψ x) (ref x hx).1 (ref x hx).2
  exact ⟨near x hx,by rw [actual,reference]; exact d⟩

end Cusp.FromGraph
