import MHDFourCusp.GeneralPrefix
import MHDFourCusp.GeneralGraphUniform

/-!
# The actual exterior background in the six-derivative restart estimate
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}

theorem reference_majorant (ref : General.Reference N n β φ ε B L d τ G T U)
    (hG : ∀ y, G y ≤ d.L/ε) (hr : Roof ε G R) :
    ∃ f : Space → ℝ, IntegrableOn f cylinder ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ z ∈ CartesianEnergy.cylinder,
      ∀ k ≤ N, ∀ α : Word k, square R s (spaceJet α (planeLift U - fun _ => background β)) z ≤ f z := by
  obtain ⟨A,hA⟩ := hr.horizontal_tail (right_mem_Icc.mpr zero_le_one) (d.D+2*(d.L/ε))
  let M := max (L*ε) (L*(ε^(102*(N+1)))⁻¹)
  let f := (cell A).indicator (fun _ => M^2)
  have hi : IntegrableOn f cylinder := by
    have hc : IntegrableOn (fun _ => M^2) (cell A) := continuousOn_const.integrableOn_Icc
    exact ((integrable_indicator_iff measurableSet_Icc).mpr hc).integrableOn
  refine ⟨f,hi,?_⟩
  intro s hs z hz k hk α
  rw [square]
  by_cases hx : |z 0| ≤ A
  · rw [show f z = M^2 from indicator_of_mem (mem_cell.mpr ⟨hx,hz⟩) _]
    apply pow_le_pow_left₀ (norm_nonneg _)
    cases k with
    | zero =>
      rw [spaceJet_zero,Pi.sub_apply]
      exact (ref.state _ (closed_buf hr (right_mem_Icc.mpr zero_le_one)
        (hr.toRegion.closed hs z))).small.trans (le_max_left _ _)
    | succ k =>
      rw [spaceJet_sub_background α (by omega)]
      exact (lift_jets ref hr.toInterior
        (right_mem_Icc.mpr zero_le_one) s hs z hz _ (by omega) α).trans (le_max_right _ _)
  · have hb := hA s hs z (lt_of_not_ge hx)
    have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    rw [push_event,horizontal_zero (W := planeLift U - fun _ => background β)
      (hb.mono fun _ hy => (physical ref.regular
        (ref.present _ (closed_buf hr ht hy.1))).1.sub contDiffAt_const)
      (hb.mono fun y hy => by rw [Pi.sub_apply,lift_tail ref hG hr ht hy.1
        (by rw [axis_event]; exact hy.2),sub_self]) α,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem stage_energy (hN : 6 ≤ N) (ref : General.Reference N n β φ ε B L d τ G T U)
    (hr : Roof ε G R) (hv : ContDiff ℝ ∞ V) (hs : s ∈ Icc (0:ℝ) 1)
    {f : Space → ℝ} (hi : IntegrableOn f cylinder)
    (hg : ∀ z ∈ CartesianEnergy.cylinder, ∀ k ≤ N, ∀ α : Word k,
      square R s (spaceJet α (planeLift U - fun _ => background β)) z ≤ f z)
    (hw : IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder)
    {E : ℝ} (hb : energy R s (raw N (V-planeLift U)) ≤ E) :
    Six.Centered.PhysicalEnergy (background β) R s V (2*(E+∫ z in cylinder, f z)) := by
  have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have aux {k} (hk : k ≤ N) (α : Word k) :
      IntegrableOn (square R s (spaceJet α (V - fun _ => background β))) cylinder ∧
      normSq R s (spaceJet α (V - fun _ => background β)) ≤ 2*(E+∫ z in cylinder, f z) := by
    have hf : ContinuousOn (square R s (spaceJet α (V - fun _ => background β))) cylinder :=
      ((restrictGraph_spaceJet_smooth (s := s) hr.smooth_all
        (fun _ => hv.contDiffAt.sub contDiffAt_const) α).continuous.norm.pow 2).continuousOn
    have hh := (hw.add hi).const_mul (2:ℝ)
    have he (z) (hz : z ∈ CartesianEnergy.cylinder) :=
      lift_smooth ref hr.toInterior ht s hs z hz
    have hl (z) (hz : z ∈ CartesianEnergy.cylinder) :
        square R s (spaceJet α (V - fun _ => background β)) z ≤
          2*(squares R s (raw N (V-planeLift U)) z + f z) := by
      refine le_trans (two_squares ?_) (mul_le_mul_of_nonneg_left
        (add_le_add (raw_square hk α (V-planeLift U) (push R (event s z))) (hg z hz _ hk α))
        zero_le_two)
      simp only [spaceJet,JetEstimate.jet_sub hv.contDiffAt (he z hz),
        JetEstimate.jet_sub hv.contDiffAt contDiffAt_const,JetEstimate.jet_sub (he z hz) contDiffAt_const]
      abel
    obtain ⟨hi',hb'⟩ := squeeze hf (fun _ _ => sq_nonneg _) hh hl
    refine ⟨hi',hb'.trans ?_⟩
    simp only [Pi.add_apply,integral_const_mul,integral_add hw hi]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hb _) zero_le_two
  constructor
  · simpa only [spaceJet_zero] using aux (Nat.zero_le N) (fun _ => 0)
  · intro k hk hu α
    simpa only [spaceJet_sub_background α hk] using aux (hu.trans hN) α

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.reference_majorant
#print axioms MHDFourCusp.MHD.General.Comparison.stage_energy
