import LevelOpen
import LevelTransfer

/-!
# A periodic graph on the closed comparison strip

The initial mass controls the endpoint and slope inequalities on K.
We first extend these strict inequalities to an open set containing K.
This step uses compactness of the transverse parameter space. We then
use compactness of K to extend the inverse to a smooth periodic function.
Uniqueness on each fiber identifies its value at the endpoints of the
time interval as well as in the interior.
-/
namespace Cusp.Reg
open FromGraph Normal Strip Set Filter
open scoped ContDiff Topology

variable {D ι : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n J N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {M : ℝ} {k : Fin (n+1)} {R : Region e t o L E J N M}

set_option maxHeartbeats 2000000 in
theorem MovingRegion.level_patch (P : MovingRegion R k) (b : Symbols ι E)
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R k U V →
    mass e t N R.lo R.up o L U V R.start ≤ δ →
    ∀ (a : κ), a ≠ t → ∀ (θ l : D →L[ℝ] ℝ) (U₀ : E) (lo hi : D → ℝ) (K : Set (ℝ × ℝ)),
    IsCompact K → ∀ {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (period : ι → D) (X : ℝ × ℝ → Ω → D), Continuous (Function.uncurry X) →
    (∀ i, θ (period i) = 0) → (∀ i, l (period i) = 0) →
    Continuous lo → Continuous hi →
    (∀ i, Function.Periodic lo (period i)) → (∀ i, Function.Periodic hi (period i)) →
    (∀ i, Function.Periodic U (period i)) →
    (∀ x, ∃ z v, x = X (θ x,l x) z + v ∧ θ v = 0 ∧ l v = 0 ∧
      Function.Periodic U v ∧ Function.Periodic lo v ∧ Function.Periodic hi v) →
    (∀ p z, (θ (X p z),l (X p z)) = p) →
    (∀ x, (θ x,l x) ∈ K →
      θ x ∈ Icc R.start R.stop ∧ lo x ≤ hi x ∧
      (∀ r ∈ Icc (lo x) (hi x), ∃ z ∈ Icc (P.d.left (θ x)) (P.d.right (θ x)),
        ∃ Δ : D, o (θ x) + L z + Δ = x + (r-l x) • e a ∧
          Function.Periodic U Δ ∧ Function.Periodic V Δ) ∧
      (∀ r ∈ Icc (lo x) (hi x), c ≤ branchSlope e a l b V x r) ∧
      branchLabel e a l b U₀ V x (lo x) + ε ≤ l x ∧
      l x ≤ branchLabel e a l b U₀ V x (hi x) - ε) →
    ∃ B, K ⊆ B ∧ Bracket e a θ l b U₀ U period lo hi B ∧
    ∃ Φ : D → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ i, Function.Periodic Φ (period i)) ∧
      ∀ x, (θ x,l x) ∈ K →
        (∀ᶠ z in 𝓝 x, InnerRoot (branchLabel e a l b U₀ U z) (lo z) (hi z) (l z) (Φ z)) ∧
        ∃ v, InnerRoot (branchLabel e a l b U₀ V x) (lo x) (hi x) (l x) v ∧ |Φ x-v| ≤ ε/c := by
  obtain ⟨δ,hd,transfer⟩ := P.level_transfer b hc he
  refine ⟨δ,hd,?_⟩
  intro U V sol init a ha θ l U₀ lo hi K hK Ω _ _ period X hX clock label left right
    left_period right_period periodic cover coord data
  obtain ⟨bounds,slope,roots⟩ := transfer U V sol init a ha θ l U₀ lo hi K data
  obtain ⟨B,sub,br⟩ := bracket_open_of_slice X hX clock label left right
    left_period right_period sol.regular.hu periodic cover coord bounds slope
  obtain ⟨Φ,smooth,per,near⟩ := br.select hK sub
  refine ⟨B,sub,br,Φ,smooth,per,?_⟩
  intro x hx
  obtain ⟨u,v,hu,hv,d⟩ := roots x hx
  have point := (near x hx).self_of_nhds
  have eq := hu.2.2 (Φ x) (Ioo_subset_Icc_self point.1) point.2.1
  refine ⟨near x hx,v,hv,?_⟩
  rw [eq]
  exact d

end Cusp.Reg
