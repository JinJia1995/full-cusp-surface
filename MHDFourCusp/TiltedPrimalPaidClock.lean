import MHDFourCusp.TiltedPrimalPaidPrice
import MHDFourCusp.TiltedLowerClockScale

/-! The clock bound is chosen on a compact entrance box, before the
amplitude and chart are fixed. Every positive clock jet costs one ε. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart Eigen D dy)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerLapse_derivative)
open scoped ContDiff

private theorem primal_clock_jet (ψ : Point → ℝ) (x : Point) (ε : ℝ)
    (β : Word) (hb : 0 < β.length) (hψ : ContDiffAt ℝ ∞ ψ x) :
    jet β (clockScalar (F := State × ℝ) (lowerLapse ψ ε)) x =
      ε • jet β (clockScalar (F := State × ℝ) ψ) x := by
  let E := State × ℝ
  let I := ContinuousLinearMap.id ℝ E
  let Y := clockScalar (F := E) ψ
  have hY : ContDiffAt ℝ ∞ Y x := hψ.smul contDiffAt_const
  have heq : clockScalar (F := E) (lowerLapse ψ ε) = fun y => I + ε • Y y := by
    funext y
    simp only [Y,clockScalar,lowerLapse,add_smul,one_smul,mul_smul,I]
  have h₀ : jet β (fun _ => I) x = 0 := by
    cases β with
    | nil => simp at hb
    | cons i γ =>
      have hh : step i (fun _ : Point => I) = fun _ => 0 := by
        funext z
        simp [step,Chain.directional]
      rw [jet_cons,hh,jet_zero]
  rw [heq,jet_add contDiffAt_const (contDiffAt_const.smul hY),h₀,zero_add]
  exact jet_linear (F := E →L[ℝ] E) hY (ε • ContinuousLinearMap.id ℝ (E →L[ℝ] E)) β

theorem primal_profile_family (P : ClockProfiles) (N : ℕ) {A : Set Point}
    (hA : IsCompact A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ψ, P.Mem ψ →
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ x ∈ A,
      |lowerLapse ψ ε x| ≤ 1 + L ∧
      ∀ β : Word, 0 < β.length → β.length ≤ N →
        ‖jet β (clockScalar (F := State × ℝ) (lowerLapse ψ ε)) x‖ ≤ ε * L := by
  obtain ⟨L,hL,h⟩ := P.jet_bound N hA
  refine ⟨L,hL,?_⟩
  intro ψ hψ ε he he₁ x hx
  have h₀ : |ψ x| ≤ L := h ψ hψ x hx [] (Nat.zero_le _)
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_nonneg he]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) he₁).trans h₀)
  intro β hb hn
  rw [primal_clock_jet ψ x ε β hb hψ.smooth.contDiffAt]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs,abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left ((Top.lower_clock_scalar_bound (State × ℝ)
    hψ.smooth.contDiffAt β).trans (h ψ hψ x hx β hn)) he

theorem primal_profile_compact (ψ : Point → ℝ) (N : ℕ) {A : Set Point}
    (hA : IsCompact A) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ L : ℝ, 0 ≤ L ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ x ∈ A,
      |lowerLapse ψ ε x| ≤ 1 + L ∧
      ∀ β : Word, 0 < β.length → β.length ≤ N →
        ‖jet β (clockScalar (F := State × ℝ) (lowerLapse ψ ε)) x‖ ≤ ε * L := by
  obtain ⟨L,hL,h⟩ := primal_profile_family (.fixed ψ hψ) N hA
  exact ⟨L,hL,h ψ (ClockProfiles.fixed_mem ψ hψ)⟩

def primalProfileCost (N : ℕ) (C L : ℝ) : ℝ :=
  (1 + L) * C + (2:ℝ)^N * (L * (C + 2))

theorem primal_rate_cost_le (N : ℕ) {C ε L G : ℝ} (hc : 0 ≤ C) (hL : 0 ≤ L)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hg : 1/2 ≤ G) (hG : |G| ≤ 1 + L) :
    primalRateCost N (C / ε) G (ε * L) ≤ primalProfileCost N C L / ε := by
  have hh : |G|⁻¹ ≤ 2 := by
    have hp : 0 < |G| := (by norm_num : (0:ℝ) < 1/2).trans_le (hg.trans (le_abs_self _))
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [hg,le_abs_self G]
  have h₁ : |G|⁻¹ ≤ 2 / ε := hh.trans ((le_div_iff₀ he).mpr (by linarith))
  have h₂ : ε * L ≤ L := mul_le_of_le_one_left hL he₁
  calc
    _ ≤ (1 + L) * (C / ε) + (2:ℝ)^N * (L * (C / ε + 2 / ε)) :=
      add_le_add (mul_le_mul_of_nonneg_right hG (div_nonneg hc he.le))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul h₂ (add_le_add le_rfl h₁) (by positivity) hL) (by positivity))
    _ = _ := by unfold primalProfileCost; ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.primal_profile_family
