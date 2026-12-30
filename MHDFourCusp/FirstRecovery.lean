import MHDFourCusp.FirstGap
import MHDFourCusp.FirstWords

/-!
# Spatial derivatives on the last regular horizontal disk

Use the pointwise recovery estimate at scale ε¹⁴. Its quadratic
dilation costs ε^(−28 k) at order k. We keep this dependence on k
until the dilation of the physical disk.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 9700
noncomputable section
namespace MHDFourCusp.RegularCost.Horizontal
open MHD MHD.PlaneEquations PlaneRays PlaneFlow Regional Set Filter Topology Family
open scoped ContDiff

theorem recovery_away {r W : ℝ} (N : ℕ) (hr : 0 < r) (hW : 0 < W) :
    ∃ B > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {V}, Regular (fun _ => τ rightFast) V ε →
      ∀ z : PlaneFlow.Point, 0 ≤ z.1 → z.1 = τ rightFast-ε^50 →
        W*ε^6 ≤ |z.2-x rightFast| →
        ‖V z-rest‖ ≤ B*ε ∧
        ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k V z‖ ≤ B*(ε^(28*k))⁻¹ := by
  obtain ⟨K,hk,ho,_,C,hc,he⟩ := estimates N (p := 3) (A := 18) (τ := 73) (δ := 1/2)
    (by decide) horizon_pos.le (by norm_num) le_rfl (by norm_num [Entry.radius]) (by norm_num)
  obtain ⟨B,hb,est⟩ := PowerRecovery.pointwise N hk ho hc.le zero_lt_one
  refine ⟨max C B,hc.trans_le (le_max_left _ _),?_⟩
  filter_upwards [he,gap_away hr hW] with ε reg gap D C₀ T U τ a x g V v z hz ht hx
  have e := reg _ _ v (fun _ => (cap g).le)
  have hε := e.pos
  have inside : Below (fun _ => τ rightFast) z :=
    ⟨hz,ht.trans_lt (sub_lt_self _ (pow_pos hε 50))⟩
  have hh := est _ _ 1 z 3 18 ε (ε^14) e.bg inside hε.le e.small (pow_pos hε _)
    (pow_le_one₀ hε.le e.small)
  refine ⟨(e.state z inside).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le),?_⟩
  intro k hn
  rw [show ε^(28*k) = ((ε^14)^2)^k by rw [← pow_mul,← pow_mul,← Nat.mul_assoc]]
  refine le_trans (hh ?_ k hn) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rcases le_total z.1 73 with early | late
  · exact Or.inl (e.early z inside early)
  · exact Or.inr ⟨e.late z inside late,gap g v z ht hx late⟩

end MHDFourCusp.RegularCost.Horizontal
end
#print axioms MHDFourCusp.RegularCost.Horizontal.recovery_away
