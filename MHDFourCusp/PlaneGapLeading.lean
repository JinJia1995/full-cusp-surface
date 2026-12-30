import MHDFourCusp.PressureControl

/-!
# The leading speed derivative at fixed pressure label

The characteristic speed is differentiated in the pressure direction
before estimating it. The large characteristic amplitude and μ then
cancel exactly. The vector N/ε and the speed derivative divided by ε
are both values of a single smooth function at distance O(ε) from
the rest state. This gives a common first-order error estimate up to
the terminal slice, without dividing by the spacing.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open PlaneRays (X)
open scoped ContDiff

variable {ε η D r R ρ l t b d s y x₀ B : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {q : Point} {K : Set State}

theorem normalized_scale (i : Family) (u : State) (ε d : ℝ) :
    normalized i u (row (ε*d)) = ε • normalized i u (row d) := by
  rw [normalized,normalized,row_column,row_column,smul_smul]
  congr 1
  simp only [mul_inv,inv_inv]
  ring

theorem regular_scale (i : Family) (z : State × (Family → ℝ)) (he : ε ≠ 0) (d : ℝ) :
    regular i (row (ε*d)) z = regular i (row d) z := by
  have hh (v : State) : row (ε*d) v * ε = row d v := by
    change (ε*d)⁻¹ * v p * ε = d⁻¹ * v p
    rw [mul_inv]
    linear_combination d⁻¹ * v p * inv_mul_cancel₀ he
  rw [regular,regular,project_apply,project_apply,normalized_scale,smul_smul,hh]

theorem regular_smul (i : Family) (u : State) (v : Family → ℝ) (b : ℝ) (d : ℝ) :
    regular i (row d) (u,b • v) = b • regular i (row d) (u,v) := by
  simp only [regular,Pi.smul_apply,smul_eq_mul,smul_smul,← map_smul,Finset.smul_sum]

namespace Window
variable (w : Window i U l t b x₀ d R)

theorem speed_label (hq : q ∈ outgoing (Ioc l t) R) :
    w.j 0 1 q / w.μjet 0 0 q = fderiv ℝ (eigenvalue i) (w.Z q) (w.N q) := by
  have ha := (w.ch.trajectory.label_derivative (w.maps hq).1 (w.maps hq).2 0 1).comp
    q.2 (w.label_inverse hq)
  have he := (eigenvalue_smooth i (w.state_domain hq)).differentiableAt (by simp)
  have hv := he.hasFDerivAt.comp_hasDerivAt q.2 (w.numerator hq)
  rw [div_eq_mul_inv]
  refine ha.unique (hv.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds hq.2] with y hy
  exact w.ch.flow w.domain (w.maps (show (q.1,y) ∈ outgoing (Ioc l t) R from ⟨hq.1,hy⟩))

theorem J_bound (hq : q ∈ outgoing (Ioc l t) R) (hj : |w.j 0 0 q| ≤ B) :
    |w.J q| ≤ 2*B := by
  change |w.j 0 0 q / w.μ (w.H q)| ≤ _
  rw [abs_div,abs_of_pos (w.μ_pos hq),div_le_iff₀ (w.μ_pos hq)]
  linarith only [hj,mul_le_mul_of_nonneg_left (w.μ_bounds hq).1.le
    ((abs_nonneg _).trans hj)]

end Window

namespace Leading

abbrev Space := State × (Family → ℝ)

def n (i : Family) (z : Space) :=
  normalized i z.1 (row (Pressure.slope i)) + regular i (row (Pressure.slope i)) z

def pair (i : Family) (z : Space) :=
  (n i z, fderiv ℝ (eigenvalue i) z.1 (n i z))

theorem smooth_pair (i : Family) : ContDiffAt ℝ 1 (pair i) (rest,0) := by
  have hr := row_ne i rest_oblique.1 (slope_ne i)
  have hn : ContDiffAt ℝ ∞ (n i) (rest,0) :=
    ((normalized_smooth (u := ((rest,0) : Space).1) rest_oblique hr).comp
      ((rest,0) : Space) contDiffAt_fst).add (regular_smooth (z := (rest,0)) rest_oblique hr)
  exact (hn.prodMk ((((eigenvalue_smooth i (u := ((rest,0) : Space).1) rest_oblique).fderiv_right
    (m := ∞) (by simp)).comp ((rest,0) : Space) contDiffAt_fst).clm_apply hn)).of_le (by simp)

theorem at_rest (i : Family) :
    pair i (rest,0) = (Pressure.slope i • column i rest,-i.k) := by
  have h : n i (rest,0) = Pressure.slope i • column i rest := by
    simp [n,regular,normalized_rest]
  rw [pair,h,map_smul,smul_eq_mul]
  exact Prod.ext rfl ((mul_comm _ _).trans (slope_compression i))

def input (w : Reference ε η R U τ a x i) (q : Point) : Space :=
  (w.Z q,(w.J q/ε) • w.ch.weakWave (w.H q))

theorem input_eq (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (he : 0 < ε) :
    (w.N q,w.j 0 1 q / w.μjet 0 0 q) = ε • pair i (input w q) := by
  have hn : w.N q = ε • n i (input w q) := by
    have h₁ : normalized i (w.Z q) (row (denom i ε)) =
        ε • normalized i (w.Z q) (row (Pressure.slope i)) := normalized_scale _ _ _ _
    have h₂ : w.V q = regular i (row (Pressure.slope i)) (w.Z q,w.ch.weakWave (w.H q)) :=
      regular_scale _ _ he.ne' _
    rw [w.N_eq hq,h₁,h₂,n,input]
    simp only [regular_smul,smul_add,smul_smul,mul_div_cancel₀ _ he.ne']
  rw [w.speed_label hq,hn,map_smul]
  rfl

def size (B : ℝ) := B + 2*B*B

theorem input_close (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (he : ε ≤ 1) :
    dist (input w q) (rest,0) ≤ size B * ε := by
  obtain ⟨hu,hw⟩ := incoming_state_bounds h c w.ch (w.maps hq)
  have hj := w.J_bound hq (incoming_spacing_bounds h c w.ch (w.maps hq) 0 0 (by decide)).1
  have hb := c.cost
  have hp := c.pos
  rw [input,Prod.dist_eq,dist_eq_norm,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_div,abs_of_pos hp]
  refine max_le (hu.trans ?_) ?_
  · apply mul_le_mul_of_nonneg_right _ hp.le
    exact le_add_of_nonneg_right (by positivity)
  · refine le_trans (mul_le_mul (div_le_div_of_nonneg_right hj hp.le) hw
      (norm_nonneg _) (by positivity)) ?_
    calc
      _ = 2*B*B*ε^2 := by field_simp; ring
      _ ≤ 2*B*B*ε := mul_le_mul_of_nonneg_left (sq_le hp.le he) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb.le) hp.le

/-- One Lipschitz estimate controls both the normalized state column
and the numerator of the time derivative of the spacing. -/
theorem lipschitz (B : ℝ) (i : Family) :
    ∃ L > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z, dist z ((rest,0) : Space) ≤ size B * ε →
      dist (pair i z) (pair i (rest,0)) ≤ L*ε := by
  obtain ⟨L,S,hS,hl⟩ := (smooth_pair i).exists_lipschitzOnWith
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hS
  have hs : ∀ᶠ ε in 𝓝 (0:ℝ), size B * ε < δ :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simpa using hδ)
  refine ⟨max 1 (L * size B),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs,self_mem_nhdsWithin] with ε he hp z hz
  refine le_trans (hl.dist_le_mul z (hd (Metric.mem_ball.mpr (hz.trans_lt he)))
    (rest,0) (mem_of_mem_nhds hS)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left hz L.coe_nonneg) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (show 0 < ε from hp).le

theorem estimate (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (he : ε ≤ 1)
    {L : ℝ} (hl : ∀ z, dist z ((rest,0) : Space) ≤ size B * ε →
      dist (pair i z) (pair i (rest,0)) ≤ L*ε) :
    ‖w.N q - ε • (Pressure.slope i • column i rest)‖ ≤ L*ε^2 ∧
    |w.j 0 1 q / w.μjet 0 0 q + ε*i.k| ≤ L*ε^2 := by
  have hh := mul_le_mul_of_nonneg_left (hl _ (input_close h c w hq he)) c.pos.le
  have heq := dist_smul₀ ε (pair i (input w q)) (pair i (rest,0))
  rw [Real.norm_eq_abs,abs_of_pos c.pos] at heq
  rw [← heq] at hh
  rw [← input_eq w hq c.pos,at_rest,Prod.smul_mk,Prod.dist_eq,dist_eq_norm,Real.dist_eq,
    smul_eq_mul,mul_neg,sub_neg_eq_add,show ε * (L * ε) = L*ε^2 by ring] at hh
  exact max_le_iff.mp hh

end Leading
end MHDFourCusp.Terminal
end
