import MHDFourCusp.FirstRecovery
import MHDFourCusp.FirstRescale

/-!
# Actual Cauchy data for the exterior restart

The comparison is used only on the earlier open horizontal slab. All
spatial derivatives below are those of the same greatest development.
-/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 9500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
open Cusp PressureEnergy Set Filter Topology Regional RegularCost Family
open PressureWord.Top.Joint.Fiber (atLabel)
open PressureWord.Top.Joint.Collar (instant space_axis slab)
open FullBoundary (Development Greatest)
open scoped ContDiff

variable {N : ℕ} {r W : ℝ}

theorem far_data (hN : 6 ≤ N) (hr : 0 < r) (hW : 0 < W) :
    ∃ (P : ℕ) (B : ℝ), 0 < P ∧ 0 < B ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ ξ : Space → State, (ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) → SmallData N P ε ξ →
      (∀ z, Divergence.datumDiv ξ z = 0) →
      ∀ u : Development (perturbedProblem ε ξ), Greatest u →
      let s := τ rightFast-ε^50
      ∀ y : Space, W*ε^6 ≤ |y 0-x rightFast| →
        ContDiffAt ℝ ∞ (slab u.sol s) y ∧ ‖slab u.sol s y-rest‖ ≤ B*ε ∧
        ∀ k, k+3 ≤ N → ‖iteratedFDeriv ℝ k (slab u.sol s) y‖ ≤ B*(ε^(28*k))⁻¹ := by
  obtain ⟨P,hP,cmp⟩ := first_complete hN (le_refl 2) hr
  obtain ⟨B,hB,recov⟩ := Horizontal.recovery_away N hr hW
  have one : 1 ≤ (3:ℝ)^N := one_le_pow₀ (by norm_num)
  refine ⟨P,3^N*(1+B),hP,by positivity,?_⟩
  filter_upwards [cmp,recov,Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT PlaneEndpoint.gap_pos]
    with ε comp rec' he hg D C T U τ a x g ξ smooth small div u hu s y away
  have hε := g.formation.endpoints.separation.positive
  have st : 0 < s :=
    sub_pos.mpr ((pow_le_one₀ hε.le he.2.le).trans_lt
      ((one_lt_div hε).mpr hg.2 |>.trans (g.formation.endpoints.separation.start _)))
  have lt : s < τ rightFast-ε^50/2 :=
    sub_lt_sub_left (half_lt_self (pow_pos hε _)) _
  obtain ⟨V,v,cc⟩ := comp g
  let z := atLabel s y
  have tz : clock z = s := instant s y
  have t : (planeProj z).1 = s := instant s y
  have ax : (planeProj z).2 = y 0 := space_axis s y
  have hz := st.trans_eq t.symm
  have inside : PlaneFlow.Below (fun _ => τ rightFast) (planeProj z) :=
    ⟨hz.le,t.trans_lt (sub_lt_self _ (pow_pos hε 50))⟩
  obtain ⟨sm,_,_,bound⟩ :=
    (cc ξ smooth small div u hu z (st.le.trans_eq tz.symm) (tz.trans_lt lt)).2 (st.trans_eq tz.symm)
  obtain ⟨near,words⟩ := rec' g v (planeProj z) hz.le t (by rw [ax]; exact away)
  have eq := (extracted v inside).1
  have zero := bound 0 (by omega) (fun _ => 0)
  rw [spaceJet_zero,Pi.sub_apply] at zero
  have fee : ε^2/2 ≤ ε := (half_le_self (by positivity : 0 ≤ ε^2)).trans
    (pow_le_of_le_one hε.le he.2.le (by decide))
  refine ⟨sm.comp y (f := atLabel s) (contDiffAt_const.add (Cartesian.spatial 2).contDiff.contDiffAt),?_,?_⟩
  · have ab := (norm_sub_le_norm_sub_add_norm_sub (u.sol z) (planeLift V z) rest).trans
      (add_le_add (zero.trans fee) near)
    refine ab.trans ?_
    rw [← one_mul ε, one_mul ε,← one_add_mul]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) one) hε.le
  intro k hk
  have hp := pow_pos hε (28*k)
  have inv : 1 ≤ (ε^(28*k))⁻¹ := one_le_inv₀ hp |>.mpr (pow_le_one₀ hε.le he.2.le)
  suffices ∀ β : Word k, ‖spaceJet β u.sol z‖ ≤ (1+B)*(ε^(28*k))⁻¹ by
    refine (spatial_norm sm (by positivity) this).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ N)) (by positivity)) (by positivity)
  intro β
  have hβ := ((spaceJet_le_iterated β eq).trans (planeLift_le_iterated k v inside)).trans
    (words k (by omega))
  have split : spaceJet β u.sol z =
      spaceJet β (u.sol-planeLift V) z + spaceJet β (planeLift V) z := by
    rw [spaceJet,spaceJet,spaceJet,JetEstimate.jet_sub sm eq,sub_add_cancel]
  rw [split,add_mul,one_mul]
  exact (norm_add_le _ _).trans
    (add_le_add ((bound k hk β).trans (fee.trans (he.2.le.trans inv))) hβ)

end MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.far_data
