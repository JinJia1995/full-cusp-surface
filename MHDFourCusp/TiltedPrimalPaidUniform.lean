import MHDFourCusp.TiltedPrimalPaidSum
import MHDFourCusp.TiltedPrimalPaidClock
import MHDFourCusp.TiltedPrimalPaidWindow

/-! The half power from the minimum spacing supplies exactly twenty
powers of ε when compared to the 9/10 price on the entrance window.
One pays for normalization of the position source. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart Eigen D dy)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerLapse_derivative)
open scoped ContDiff

theorem primal_paid_family
    (e : Eigen) (K : Set Q) (N : ℕ) (U : ℝ) (P : ClockProfiles) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hA : IsCompact A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ, P.Mem ψ → (∀ z, D dt ψ z = 0) →
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ x : Point) (m ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      x ∈ A → -(1/2 : ℝ) ≤ ε * ψ x →
      0 < m → m ≤ q.J (F x) → q.J (F x) ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε → t dt = 1 → t (dy 0) = 0 →
      Smooth q (F x) → LowerMatrix.normalized ε (state q (F x)) ∈ K →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
        m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) →
      let S := pulledScaledSize q F ε N m x
      let E := ∑ α ∈ Hierarchy.positive N, m ^ (2 * power α) *
        |D dt (fun y => ‖(pulledStateJet q F α y).1‖^2 + (pulledPositionJet q F α y)^2) x|
      E ≤ C / ε * m ^ (-(1:ℝ)/2) * S^2 ∧
      ∀ H : ℝ, 0 ≤ H → m ≤ 2 * H * ε^50 →
        E ≤ C * (2*H)^((2:ℝ)/5) * ε^19 * m^(-(9:ℝ)/10) * S^2 := by
  obtain ⟨C,hc,hC⟩ := primal_composition e K N U hK hr hU
  obtain ⟨L,hL,hl⟩ := primal_profile_family P N hA
  let M := ((Hierarchy.positive N).card : ℝ) * (4 * primalProfileCost N C L)
  have hM : 0 ≤ M := by unfold M primalProfileCost; positivity
  refine ⟨M,hM,?_⟩
  intro ψ hp h₀
  have hψ := hp.smooth
  intro q t d₀ x m ε g F hx hx₀ hm hmin hJ he he₁ hqe ht hy hq hk hLow S E
  have hgn : 1/2 ≤ g x := by unfold g lowerLapse; linarith only [hx₀]
  have hne : g x ≠ 0 := by linarith only [hgn]
  have hg₀ : ∀ᶠ y in 𝓝 x, D dt g y = 0 := by
    refine Eventually.of_forall fun y => ?_
    rw [lowerLapse_derivative ψ ε y _ (hψ.differentiable (by simp) y),h₀,mul_zero]
  have hgs : ContDiffAt ℝ ∞ g x := contDiffAt_const.add (contDiffAt_const.mul hψ.contDiffAt)
  obtain ⟨hG,hΓg⟩ := hl ψ hp ε he.le he₁ x hx
  have hh := primal_paid_sum q t d₀ g x e K N m ε U C (ε * L) hN hm hmin hJ
    he he₁ hU hqe ht hy hq hne hg₀ hgs (mul_nonneg he.le hL) hΓg hk hr hc hC hLow
  have hbound : E ≤ M / ε * m ^ (-(1:ℝ)/2) * S^2 := by
    refine hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm.le _)) (sq_nonneg S))
    have hcost := primal_rate_cost_le N hc hL he he₁ hgn hG
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 4))
      (Nat.cast_nonneg (Hierarchy.positive N).card)).trans_eq ?_
    unfold M
    ring
  exact ⟨hbound,fun H hH hcap => hbound.trans (primal_amplitude_window hm he hH hM hcap)⟩

theorem primal_paid_uniform
    (e : Eigen) (K : Set Q) (N : ℕ) (U : ℝ) (ψ : Point → ℝ) (A : Set Point)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hA : IsCompact A) (hψ : ContDiff ℝ ∞ ψ) (h₀ : ∀ z, D dt ψ z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ x : Point) (m ε : ℝ),
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      x ∈ A → -(1/2 : ℝ) ≤ ε * ψ x →
      0 < m → m ≤ q.J (F x) → q.J (F x) ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε → t dt = 1 → t (dy 0) = 0 →
      Smooth q (F x) → LowerMatrix.normalized ε (state q (F x)) ∈ K →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
        m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) →
      let S := pulledScaledSize q F ε N m x
      let E := ∑ α ∈ Hierarchy.positive N, m ^ (2 * power α) *
        |D dt (fun y => ‖(pulledStateJet q F α y).1‖^2 + (pulledPositionJet q F α y)^2) x|
      E ≤ C / ε * m ^ (-(1:ℝ)/2) * S^2 ∧
      ∀ H : ℝ, 0 ≤ H → m ≤ 2 * H * ε^50 →
        E ≤ C * (2*H)^((2:ℝ)/5) * ε^19 * m^(-(9:ℝ)/10) * S^2 := by
  obtain ⟨C,hC,h⟩ := primal_paid_family e K N U (.fixed ψ hψ) A hN hU hK hr hA
  exact ⟨C,hC,h ψ (ClockProfiles.fixed_mem ψ hψ) h₀⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.primal_paid_family
