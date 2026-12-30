import MHDFourCusp.PressureShape

/-!
# The regular numerator of the longitudinal gradient

We evaluate the derivative of the physical development before
multiplying by the spacing. The result is the pressure label
derivative of the pulled-back field. Its pressure component is
exactly the signed normalization used to define the label.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open PlaneRays (X)
open scoped ContDiff

variable {ε η D r R B l t b x₀ δ : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {q : Point} {K : Set State}
  {d : Development (planeProblem ε)}

def vectorCost (B : ℝ) := 2 * Real.sqrt (Fintype.card Slot) * B

theorem vectorCost_pos (hB : 0 < B) : 0 < vectorCost B := by
  have hp : 0 < Fintype.card Slot := Fintype.card_pos
  unfold vectorCost
  positivity

theorem dz_bound (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i))
    (hq : q ∈ past ((timingData i).time ε-η) (τ i) (a i)) :
    ‖ch.dz q (0,1)‖ ≤ Real.sqrt (Fintype.card Slot) * (B*ε) := by
  refine Physical.vector_bound (mul_pos c.cost c.pos).le ?_
  intro j
  have hd : DifferentiableAt ℝ (pulled U (X U i)) q :=
    (ch.live q hq).diff.comp _ (Interaction.graph_hasFDerivAt (ch.ray q hq).diff).differentiableAt
  have he := bounds_on_past h c hq (.stateLabel j) 0 0 (by decide)
  change |fderiv ℝ (coord j ∘ pulled U (X U i)) q (0,1)| ≤ B*ε at he
  rw [fderiv_comp q (coord j).differentiableAt hd,(coord j).fderiv] at he
  rw [ch.in_past hq,Real.norm_eq_abs]
  exact he

namespace Window
variable (w : Window i U l t b x₀ δ R)

def N : Field := fun q => (w.μ (w.H q))⁻¹ • w.ch.dz (w.H q) (0,1)

theorem numerator (hq : q ∈ outgoing (Ioc l t) R) :
    HasDerivAt (fun y => w.Z (q.1,y)) (w.N q) q.2 := by
  have he := (w.ch.label (w.maps hq)).scomp q.2 (w.label_inverse hq)
  exact he

theorem N_eq (hq : q ∈ outgoing (Ioc l t) R) :
    w.N q = normalized i (w.Z q) (row δ) + w.J q • w.V q :=
  (w.numerator hq).unique (w.state_label hq)

theorem N_smooth : ContDiffOn ℝ ∞ w.N (outgoing (Ioc l t) R) := by
  refine (((w.P.mu_smooth δ).comp w.smooth_H w.maps).inv ?_).smul
    ((w.ch.dz_smooth.comp w.smooth_H w.maps).clm_apply contDiffOn_const)
  exact fun _ hq => (w.μ_pos hq).ne'

theorem N_pressure (hq : q ∈ outgoing (Ioc l t) R) : w.N q p = δ := by
  have he : row δ (w.N q) = 1 := by
    rw [N,map_smul,w.P.mu_row w.ch δ (w.maps hq)]
    exact inv_mul_cancel₀ (w.μ_pos hq).ne'
  change δ⁻¹ * w.N q p = 1 at he
  rw [← div_eq_inv_mul] at he
  exact (div_eq_iff w.ne).mp he |>.trans (one_mul _)

theorem lower_N (hq : q ∈ outgoing (Ioc l t) R) : |δ| ≤ ‖w.N q‖ := by
  have he := PiLp.norm_apply_le (w.N q) p
  rwa [w.N_pressure hq,Real.norm_eq_abs] at he

theorem graph_N (hq : q ∈ outgoing (Ioc l t) R) (ht : q.1 < t) :
    w.J q • fderiv ℝ U (q.1,w.Φ q) (0,1) = w.N q := by
  have hp := w.earlier hq ht
  have he := (Interaction.graph_derivatives (w.ch.ray _ hp).diff (w.ch.live _ hp).diff).2
  rw [N,w.ch.in_past hp,pulled,he,smul_smul,J,w.ch.trajectory.eq 1 0 hp,
    div_eq_inv_mul,(w.physical hq ht).1]
  rfl

end Window

theorem upper_N (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (ht : q.1 < τ i) :
    ‖w.N q‖ ≤ vectorCost B * ε := by
  have he : (w.μ (w.H q))⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (w.μ_pos hq)).mpr (by linarith only [(w.μ_bounds hq).1])
  rw [Window.N,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (w.μ_pos hq))]
  exact (mul_le_mul he (dz_bound h c w.ch (w.earlier hq ht))
    (norm_nonneg _) (by norm_num)).trans_eq (by unfold vectorCost; ring)

def gradient (d : Development (planeProblem ε)) (s z : ℝ) (y : Y 2) :=
  fderiv ℝ d.sol (event s z y) (e (some 0))

theorem gradient_eq (h : Ready ε η D r C T U τ a x) (hd : Greatest d)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (ht : q.1 < τ i) (y : Y 2) :
    w.J q • gradient d q.1 (w.Φ q) y = w.N q := by
  have hp : PlaneFlow.Below T (planeProj (event q.1 (w.Φ q) y)) := by
    rw [planeProj_event,(w.physical hq ht).1]
    exact (h.attained_in (half_sub (w.earlier hq ht))).below
  have h₀ : 0 < time 2 (event q.1 (w.Φ q) y) := by
    rw [time_event]
    exact (show (0:ℝ) < 73 by norm_num).trans_le ((h.formation.late i).trans hq.1.1.le)
  rw [gradient,h.formation.regular.fderiv_eq h.formation.safe d hd hp h₀,
    ContinuousLinearMap.comp_apply,planeProj_event,planeProj_long]
  exact w.graph_N hq ht

theorem gradient_bounds (h : Ready ε η D r C T U τ a x) (c : Control ε K B) (hd : Greatest d)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (ht : q.1 < τ i) (y : Y 2) :
    |Pressure.slope i| ≤ w.J q * (‖gradient d q.1 (w.Φ q) y‖/ε) ∧
      w.J q * (‖gradient d q.1 (w.Φ q) y‖/ε) ≤ vectorCost B := by
  have he := congrArg norm (gradient_eq h hd w hq ht y)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (w.J_pos hq ht)] at he
  rw [←mul_div_assoc,he]
  have hl : |Pressure.slope i| * ε ≤ ‖w.N q‖ := by
    exact (show |Pressure.slope i| * ε = |denom i ε| by
      rw [denom,abs_mul,abs_of_pos c.pos,mul_comm]).trans_le (w.lower_N hq)
  exact ⟨(le_div_iff₀ c.pos).mpr hl,(div_le_iff₀ c.pos).mpr (upper_N h c w hq ht)⟩

end MHDFourCusp.Terminal
end
