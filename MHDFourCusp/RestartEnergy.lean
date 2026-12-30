import MHDFourCusp.RestartRegion
import MHDFourCusp.GraphRestartSix

/-!
# Recovering a uniform restart bound from the difference energy

The bound for a fixed roof and a fixed amplitude may be very large.
It must be independent of the fraction of the roof already reached.
In particular, the length of the support of the perturbation must
not enter the comparison with the fixed plane solution.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

theorem Roof.flat_deriv (h : Roof ε T R) :
    ∃ A, ∀ y, A ≤ |y| → deriv R y = 0 := by
  obtain ⟨A,d,hd⟩ := h.flat
  exact ⟨A+1+1,deriv_flat_of_tail (fun y hy => hd y ((lt_add_one A).trans_le hy))⟩

theorem ref_majorant (h : Ready ε 1 D r C T U τ a x) (he : ε ≤ 1)
    (g : Reference N ε B m L n T U τ x) (hr : Roof ε T R) :
    ∃ f : Space → ℝ, IntegrableOn f cylinder ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ z ∈ cylinder,
      ∀ k ≤ N, ∀ α : Word k, square R s (spaceJet α (planeLift U - fun _ => rest)) z ≤ f z := by
  have hp := h.formation.endpoints.separation.positive
  obtain ⟨A,hA⟩ := hr.horizontal_tail (right_mem_Icc.mpr zero_le_one) (1+2*(horizon/ε))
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
      exact (g.state _ (hr.below hp (right_mem_Icc.mpr zero_le_one)
        (hr.toRegion.closed hs z))).trans (le_max_left _ _)
    | succ k =>
      rw [spaceJet_sub_background α (by omega)]
      exact (ref_jets hp he g h.formation.regular hr.toInterior
        (right_mem_Icc.mpr zero_le_one) s hs z hz _ (by omega) α).trans (le_max_right _ _)
  · have hb := hA s hs z (lt_of_not_ge hx)
    have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    rw [push_event,horizontal_zero (W := planeLift U - fun _ => rest)
      (hb.mono fun _ hy => (extracted h.formation.regular
        (hr.below hp ht hy.1)).1.sub contDiffAt_const)
      (hb.mono fun y hy => by rw [Pi.sub_apply,hr.tail h ht hy.1
        (by rw [axis_event]; exact hy.2),sub_self]) α,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem two_squares {u v w : State} (h : u = v + w) : ‖u‖^2 ≤ 2*(‖v‖^2+‖w‖^2) := by
  rw [h]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans
    (by linarith only [sq_nonneg (‖v‖-‖w‖)])

theorem restart_energy (hN : 6 ≤ N) (h : Ready ε 1 D r C T U τ a x)
    (hr : Roof ε T R) (hv : ContDiff ℝ ∞ V) (hs : s ∈ Icc (0:ℝ) 1)
    {f : Space → ℝ} (hi : IntegrableOn f cylinder)
    (hg : ∀ z ∈ cylinder, ∀ k ≤ N, ∀ α : Word k,
      square R s (spaceJet α (planeLift U - fun _ => rest)) z ≤ f z)
    (hw : IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder)
    (hb : energy R s (raw N (V-planeLift U)) ≤ B) :
    Six.PhysicalEnergy R s V (2*(B+∫ z in cylinder, f z)) := by
  have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have aux {k} (hk : k ≤ N) (α : Word k) :
      IntegrableOn (square R s (spaceJet α (V - fun _ => rest))) cylinder ∧
      normSq R s (spaceJet α (V - fun _ => rest)) ≤ 2*(B+∫ z in cylinder, f z) := by
    have hf : ContinuousOn (square R s (spaceJet α (V - fun _ => rest))) cylinder :=
      ((restrictGraph_spaceJet_smooth (s := s) hr.smooth_all
        (fun _ => hv.contDiffAt.sub contDiffAt_const) α).continuous.norm.pow 2).continuousOn
    have hh := (hw.add hi).const_mul (2:ℝ)
    have he (z) (hz : z ∈ cylinder) :=
      ref_smooth h.formation.endpoints.separation.positive h.formation.regular hr.toInterior ht s hs z hz
    have hl (z) (hz : z ∈ cylinder) :
        square R s (spaceJet α (V - fun _ => rest)) z ≤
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

end MHDFourCusp.MHD.CartesianEnergy
end
