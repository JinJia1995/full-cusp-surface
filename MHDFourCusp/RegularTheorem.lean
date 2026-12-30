import MHDFourCusp.RegularArrival

/-!
# A polynomial ball of data reaching the regular entrance

All quantifiers involving the plane solution precede the quantifier
on the perturbation. The activation times and the admissible powers
therefore belong to the original four-family construction.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

open Cusp.FullBoundary

theorem ComparisonFromData.raise (e : ComparisonFromData N q ε F p P T U)
    (he : 0 < ε) (hu : ε ≤ 1) : ComparisonFromData N q ε F p (P+1) T U := by
  intro R θ V ξ hr hR a v sm
  exact e hr hR a v ⟨sm.1,sm.2.trans (pow_le_pow_of_le_one he.le hu (by omega))⟩

def StableRegular (N q : ℕ) (ε F : ℝ) (p P : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile) :=
  ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
    ∃ d : Development (perturbedProblem ε ξ), Arrival N q F p T U d

theorem regular_theorem (hN : 6 ≤ N) (hq : 2 ≤ q) :
    ∃ (D r R ρ F : ℝ) (C H I : Family → ℝ) (p P : ℕ), 0 < D ∧ 0 < r ∧
      R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧ 0 < F ∧ 0 < P ∧
      (∀ i, 0 < C i ∧ 0 < H i ∧ 0 < I i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
        PlaneConclusion ε 1 D r C T U τ a x d ∧
        (∀ i, ∃ w : Terminal.Reference ε 1 R U τ a x i,
          Terminal.Dynamics ε D r R ρ (H i) (I i) C T U τ a x d i w) ∧
        StableRegular N q ε F p P T U := by
  obtain ⟨D,r,R,ρ,B,m,L,F,C,H,I,n,p,P,hD,hr,hR,hρ,_,_,_,hF,hi,h⟩ :=
    estimates_from_data hN hq
  obtain ⟨c,ball⟩ := exists_ball
  refine ⟨D,r,R,ρ,F,C,H,I,p,P+1,hD,hr,hR,hρ,hF,Nat.succ_pos _,hi,?_⟩
  filter_upwards [h,nearby_uniform ball.pos (L+8)] with ε hε hc
  obtain ⟨T,U,τ,a,x,d,sol,ref,_,est,w⟩ := hε
  obtain ⟨_,hw⟩ := w .rightFast
  refine ⟨T,U,τ,a,x,d,sol,w,?_⟩
  intro ξ loc small hξ
  have hq' := pow_le_pow_of_le_one hc.1.le hc.2.1 hq
  have hP := pow_le_of_le_one hc.1.le hc.2.1 (Nat.succ_ne_zero P)
  change ε^(P+1) ≤ ε at hP
  exact arrival hN hw.reference.ready hc.2.1 ball
    (by linarith only [hc.1,hc.2.2,hq',sq_nonneg ε])
    (by linarith only [hc.2.2,hP,sq_nonneg ε]) ref (est.raise hc.1 hc.2.1) loc small hξ

end MHDFourCusp.MHD.CartesianEnergy
end
