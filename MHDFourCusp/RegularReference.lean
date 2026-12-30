import MHDFourCusp.RegularCoefficient
import MHDFourCusp.PowerRecovery

/-!
# The regular reference, from one Cauchy datum to all finite orders

A separate argument for the first derivative is indispensable.
The bound for higher orders is useful only in terms that multiply
a strictly lower derivative of the perturbation.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.RegularCost
open MHD PlaneRays PlaneFlow Regional Set Filter Topology MeasureTheory
open scoped ContDiff

variable {r ε B m : ℝ} {U : PlaneRays.Profile}
  {T : ℝ → ℝ} {C τ a x : Family → ℝ} {N n : ℕ}

structure Reference (N : ℕ) (ε B m L : ℝ) (n : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile)
    (τ x : Family → ℝ) : Prop extends OnGraph ε B m n T U τ x where
  range : ∀ i, 0 ≤ τ i ∧ τ i ≤ horizon/ε
  state : ∀ z, Below T z → ‖U z-rest‖ ≤ L*ε
  derivatives : ∀ h ≥ ε^50/2, ∀ z, Below (lowered T h) z → ∀ k ≤ N+1,
    ‖iteratedFDeriv ℝ k U z‖ ≤ L*(ε^(102*k))⁻¹

theorem regular_reference (N : ℕ) (hr : 0 < r) :
    ∃ (B m L : ℝ) (n : ℕ), 0 < B ∧ 0 < m ∧ 0 < L ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x → Reference N ε B m L n T U τ x := by
  obtain ⟨B,m,n,hb,hm,hg⟩ := regular_graph hr
  obtain ⟨K,hk,ho,_,C,hc,he⟩ := estimates N (p := 3) (A := 18) (τ := 73) (δ := 1/2)
    (by decide) horizon_pos.le (by norm_num) le_rfl (by norm_num [Entry.radius]) (by norm_num)
  obtain ⟨H,hH,hh⟩ := power_recovery N hk ho hc.le hm
  refine ⟨B,m,max C H,n,hb,hm,hc.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hg,he] with ε gr est D C₀ T U τ a x g
  have e := est _ _ g.formation.regular (fun y => (g.tops.horizon_bound y).le)
  refine ⟨gr g,time_range g,fun z hz => (e.state _ hz).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) e.pos.le),?_⟩
  intro h h' z hz k hk'
  have hp := (half_pos (pow_pos e.pos 50)).trans_le h'
  have hy : Below T z := ⟨hz.1,lt_of_lt_of_le hz.2 (sub_le_self _ hp.le)⟩
  exact (hh _ _ _ e z hy ((gr g).gap h h' z hz) k hk').trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (pow_pos e.pos _).le))

open Cusp.FullBoundary

theorem from_data (N : ℕ) :
    ∃ (D r R ρ B m L : ℝ) (C H I : Family → ℝ) (n : ℕ), 0 < D ∧ 0 < r ∧
      R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧ 0 < B ∧ 0 < m ∧ 0 < L ∧
      (∀ i, 0 < C i ∧ 0 < H i ∧ 0 < I i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
        PlaneConclusion ε 1 D r C T U τ a x d ∧
        Reference N ε B m L n T U τ x ∧
        ∀ i, ∃ w : Terminal.Reference ε 1 R U τ a x i,
          Terminal.Dynamics ε D r R ρ (H i) (I i) C T U τ a x d i w := by
  obtain ⟨D,r,R,ρ,C,H,I,hD,hr,_,hR,hρ,hC,h⟩ := Terminal.plane_dynamics
  obtain ⟨B,m,L,n,hB,hm,hL,hg⟩ := regular_reference N hr
  refine ⟨D,r,R,ρ,B,m,L,C,H,I,n,hD,hr,hR,hρ,hB,hm,hL,hC,?_⟩
  filter_upwards [h,hg] with ε he ge
  obtain ⟨T,U,τ,a,x,d,sol,chart⟩ := he
  obtain ⟨w,hw⟩ := chart .rightFast
  exact ⟨T,U,τ,a,x,d,sol,ge hw.reference.ready,chart⟩

end MHDFourCusp.RegularCost
end
