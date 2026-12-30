import MHDFourCusp.FirstWindow

/-!
# Uniform continuation through the first time outside the central band

The slab and all new cylinders are included in the given greatest
development. The arrival with the flat reference provides the base
of every cylinder, without any strip regularity hypothesis at the
first time. Constants and the integer length are common to all data.
-/
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 11200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
open Cusp PressureEnergy Set Filter Topology Regional RegularCost Family
open PressureWord.Top.Joint
open FullBoundary (Development Greatest)
open scoped ContDiff

variable {m N : ℕ} {r W : ℝ}

theorem horizontal_exterior_ball {η : ℝ} (ball : Ball η) (hN : m+9 ≤ N) (hr : 0 < r) (hW : 0 < W) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ (δ A : ℝ), 0 < δ ∧ 0 ≤ A ∧
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ ξ : Space → State, (ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) → SmallData N P ε ξ →
      (∀ z, Divergence.datumDiv ξ z = 0) →
      ∀ u : Development (perturbedProblem ε ξ), Greatest u →
      let s := τ rightFast-ε^50
      0 < s ∧ (∀ p : Point, 0 ≤ clock p → clock p < s+ε^50/2 → p ∈ u.dom) ∧
      ∀ y : Space, W*ε^6 ≤ |y 0-x rightFast| →
        Collar.Interior u u.sol s δ (3*ε^50) 1 A m y ∧
        ∀ p : Point, s ≤ clock p → clock p-s ≤ 3*ε^50 → ‖Cartesian.spaceProj 2 p-y‖ ≤ δ →
          u.sol p ∈ Metric.ball rest η := by
  obtain ⟨P,hP,cmp⟩ := first_complete (by omega : 6 ≤ N) (le_refl 2) hr
  obtain ⟨Q,B,hQ,hB,dat⟩ := far_data (by omega : 6 ≤ N) hr (half_pos hW)
  have safe : Metric.ball rest η ⊆ Ω :=
    fun _ hv => (ball.oblique (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hv).le)).1
  obtain ⟨ρ,hρ,A,hA,patch⟩ := Collar.independent_patch hB.le ball.pos safe m
  refine ⟨max P Q,hP.trans_le (le_max_left _ _),?_⟩
  filter_upwards [cmp,dat,patch,exterior_radius hρ hW,Ioc_mem_nhdsGT zero_lt_one,
    Ioo_mem_nhdsGT PlaneEndpoint.gap_pos] with ε comp data solve disks he hg
  obtain ⟨L,hL,hi,short,room⟩ := disks
  have hε := he.1
  have hσ := inv_pos.mpr hL
  refine ⟨3*(L:ℝ)⁻¹/8,(1+L:ℝ)^m*A,by positivity,by positivity,?_⟩
  intro D C T U τ a x g ξ smooth small div u hu s
  have st : 0 < s :=
    sub_pos.mpr ((pow_le_one₀ hε.le he.2).trans_lt
      ((one_lt_div hε).mpr hg.2 |>.trans (g.formation.endpoints.separation.start _)))
  have endTime : s+ε^50/2 = τ rightFast-ε^50/2 := by dsimp [s]; ring
  obtain ⟨_,_,cc⟩ := comp g
  have earlier := cc ξ smooth (small.weaken_power he (le_max_left P Q)) div u hu
  refine ⟨st,fun p hp ht => (earlier p hp (ht.trans_eq endTime)).1,?_⟩
  intro y hy
  have ready : Collar.Ready (m+6) B ε L y (Collar.slab u.sol s) := by
    apply Collar.ready_scaled hε hL
    intro z hz
    obtain ⟨sm,near,bound⟩ := data g ξ smooth (small.weaken_power he (le_max_right P Q)) div
      u hu z (away_disk hy room hz)
    exact ⟨sm,near,fun n hn hk => Collar.disk_fee he hσ hi hB.le hn (bound n (by omega))⟩
  have base : Collar.Base u u.sol s (L:ℝ)⁻¹ y := by
    intro p time _
    have tp : clock p = s := time
    have sp := st.trans_eq tp.symm
    obtain ⟨mem,h⟩ := earlier p sp.le (tp.trans_lt
      ((lt_add_of_pos_right s (half_pos (pow_pos hε 50))).trans_eq endTime))
    exact ⟨mem,(h sp).1,(h sp).2.1⟩
  obtain ⟨v,q⟩ := solve L s y _ hL ready
  exact q.attach_with_range (ball.actual hu) st hσ (mul_pos hρ hσ) base short

theorem horizontal_exterior (hN : m+9 ≤ N) (hr : 0 < r) (hW : 0 < W) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ (δ A : ℝ), 0 < δ ∧ 0 ≤ A ∧
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ ξ : Space → State, (ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) → SmallData N P ε ξ →
      (∀ z, Divergence.datumDiv ξ z = 0) →
      ∀ u : Development (perturbedProblem ε ξ), Greatest u →
      let s := τ rightFast-ε^50
      0 < s ∧ (∀ p : Point, 0 ≤ clock p → clock p < s+ε^50/2 → p ∈ u.dom) ∧
      ∀ y : Space, W*ε^6 ≤ |y 0-x rightFast| →
        Collar.Interior u u.sol s δ (3*ε^50) 1 A m y := by
  obtain ⟨η,ball⟩ := exists_ball
  obtain ⟨P,hP,h⟩ := horizontal_exterior_ball ball hN hr hW
  refine ⟨P,hP,?_⟩
  filter_upwards [h] with ε solve
  obtain ⟨δ,A,hd,hA,get⟩ := solve
  refine ⟨δ,A,hd,hA,?_⟩
  intro D C T U τ a x g ξ sm small div u hu
  obtain ⟨st,old,disk⟩ := get g ξ sm small div u hu
  exact ⟨st,old,fun y hy => (disk y hy).1⟩

end MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.horizontal_exterior
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.horizontal_exterior_ball
