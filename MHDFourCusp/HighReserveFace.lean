import MHDFourCusp.HighIncomingFace
import MHDFourCusp.HighReserve

/-!
# A uniform margin around the incoming face

The residual is bounded by J ε² at the entrance. A displacement of
size 2 ε⁵ therefore leaves it below ε, so its normalized norm is at
most one. The other coordinates retain their original units. The
radius in the mass comparison covers the resulting change of norm.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology
open MHD
open MHD.PressureWord hiding rest
open MHD.PressureEnergy (Box)
open MHD.CartesianEnergy (perturbedProblem)
open FullBoundary (Development)
open LowerMatrix (normalized)

variable {ε ρ L κ M J : ℝ} {i : Family}

private theorem ReserveSmall.mem (h : ReserveSmall i ε ρ L κ M J) (he : 0 < ε)
    {v w : Q} (hw : ‖w-v‖ ≤ 2*ε^5) (hv : ‖v‖ ≤ stateBound i ρ L κ M)
    (ha : dist (v.1,v.2.1.2) (rest,0) ≤ firstCost i L ρ M * ε)
    (hr : ‖v.2.2‖ ≤ J*ε^2) :
    normalized ε w ∈ rangeSet κ (massRadius i ρ L κ M J) := by
  have hd := (norm_snd_le (w-v)).trans hw
  have ht : dist (w.1,w.2.1.2) (v.1,v.2.1.2) ≤ 2*ε^5 := by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_le ((norm_fst_le (w-v)).trans hw)
      ((norm_snd_le (w-v).2.1).trans ((norm_fst_le _).trans hd))
  have hk : dist (w.1,w.2.1.2) (rest,0) ≤ κ :=
    (dist_triangle _ (v.1,v.2.1.2) _).trans ((add_le_add ht ha).trans h.close)
  have hb : ‖w‖ ≤ stateBound i ρ L κ M + 1 := by
    linarith only [norm_sub_norm_le w v,hw,hv,h.change]
  have h₂ : ‖w.2.2 - v.2.2‖ ≤ 2*ε^5 := (norm_snd_le _).trans hd
  have h₃ : ‖w.2.2‖ ≤ ε := by
    linarith only [norm_sub_norm_le w.2.2 v.2.2,h₂,hr,h.residual]
  have h₄ : ‖ε⁻¹ • w.2.2‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_one]
    exact h₃
  have h₅ : 1 ≤ stateBound i ρ L κ M + 1 :=
    le_add_of_nonneg_left (stateBound_pos _ _ _ _ _).le
  refine ⟨Metric.mem_closedBall.mpr ?_,hk⟩
  rw [dist_zero_right,normalized,Prod.norm_def,Prod.norm_def]
  refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
  exact max_le ((norm_fst_le w).trans hb)
    (max_le ((norm_fst_le w.2).trans ((norm_snd_le w).trans hb)) (h₄.trans h₅))

variable {R δ K H V G Y Z Λ A W X : ℝ} {n q n₀ : ℕ} {B : Box}
  {τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i}

theorem HighCell.reserve
    (h : HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w)
    (he : 0 < ε) (hs : ReserveSmall i ε ρ L κ M J) :
    Reserve B (chart u w ρ) ε κ (massRadius i ρ L κ M J) := by
  intro z hz v hv
  have ht := left_mem_Icc.mpr B.time
  exact hs.mem he hv (h.energy.top.bounded _ ht z hz) (h.points _ ht z hz).first
    (h.jet _ ht z hz).residual

end MHDFourCusp.Terminal.EntranceCell
end
