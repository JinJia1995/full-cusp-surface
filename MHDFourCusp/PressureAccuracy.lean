import MHDFourCusp.PressureErrors

/-!
# Accuracy of the pressure jets on the full reference rectangle

The constant is chosen before the Cauchy amplitude and before choosing
any graph or terminal chart. This file does not restrict the pressure
label further. The error in the curvature is proportional to the label
distance plus the elapsed characteristic scale ε(τ−s) and ε.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open PlaneRays (X)
open scoped ContDiff

variable {ε η D r R ρ l t b d s y x₀ B : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {q : Point} {K : Set State}

namespace GapEstimate

theorem weak_bound (i : Family) {B : ℝ} (hB : 0 < B) :
    ∃ W > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u : State, ‖u-rest‖ ≤ B*ε →
      ∀ v : Family → ℝ, ‖v‖ ≤ B*ε^3 →
        ‖regular i (row (denom i ε)) (u,v)‖ ≤ W*ε^3 := by
  let f := regular i (row (Pressure.slope i))
  have hd : ContDiffAt ℝ 1 f (rest,0) :=
    (regular_smooth (z := (rest,0)) rest_oblique (row_ne i rest_oblique.1 (slope_ne i))).of_le
      (by simp)
  obtain ⟨L,S,hS,hl⟩ := hd.exists_lipschitzOnWith
  obtain ⟨δ,hδ,hd'⟩ := Metric.mem_nhds_iff.mp hS
  have hs : ∀ᶠ ε in 𝓝 (0:ℝ), B*ε < δ ∧ B*ε^3 < δ :=
    ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simpa using hδ)).and
    ((continuous_const.mul (continuous_id.pow 3)).continuousAt.eventually_lt continuousAt_const
      (by simpa using hδ))
  refine ⟨max 1 (L*B),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs,self_mem_nhdsWithin]
    with ε he hp u hu v hv
  have hp' : 0 < ε := hp
  have mem (w : Family → ℝ) (hw : ‖w‖ ≤ B*ε^3) : (u,w) ∈ S := by
    apply hd'
    rw [Metric.mem_ball,Prod.dist_eq,dist_eq_norm,dist_zero_right]
    exact max_lt (hu.trans_lt he.1) (hw.trans_lt he.2)
  have hh := hl.dist_le_mul (u,v) (mem v hv) (u,0) (mem 0 (by rw [norm_zero]; positivity))
  have hf : f (u,0) = 0 := by simp [f,regular]
  rw [hf,dist_zero_right,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)] at hh
  rw [denom,regular_scale _ _ hp'.ne']
  refine hh.trans ((mul_le_mul_of_nonneg_left hv L.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hp'.le _)

theorem variation_bound (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (he : ε ≤ 1) :
    |w.A q - a i| + ε*(τ i-q.1) ≤
      (2*(1+μCost B i)+1) * distance ε (τ i) q := by
  have hp := c.pos
  have ht := sub_nonneg.mpr (show q.1 ≤ τ i from hq.1.2)
  have hm := μCost_pos c.cost i
  have hv := (drift_bound h c w hq.1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sq_le hp.le he) hm.le) ht)
  have hs := mul_nonneg hp.le ht
  unfold distance
  linarith only [hs,abs_nonneg q.2,(w.distances hq).1,abs_sub q.2 (w.ray q.1),hv,
    mul_nonneg hm.le (abs_nonneg q.2)]

def jCost (B : ℝ) (i : Family) := variationCost B (μCost B i)
def mCost (B C : ℝ) (i : Family) :=
  variationCost (μCost B i) (μCost B i) + μCenter B C i

theorem jCost_pos (hB : 0 < B) (i : Family) : 0 < jCost B i := by
  have hm := μCost_pos hB i
  unfold jCost variationCost
  positivity

theorem mCost_pos (hB : 0 < B) (C : ℝ) (i : Family) : 0 < mCost B C i := by
  have hm := μCost_pos hB i
  have hc := μCenter_pos hB C i
  unfold mCost variationCost
  positivity

theorem incoming_difference (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (he : ε ≤ 1)
    (k : ℕ) (hk : k < 6) :
    |w.j k 0 q - w.ch.position (k+1) 0 (τ i,a i)| ≤
      jCost B i * distance ε (τ i) q := by
  have hv := spacing_variation h c w.ch (w.maps hq) k hk
  refine hv.trans ?_
  change B*|w.A q - a i| + B*ε*(τ i-q.1) ≤ _
  unfold jCost variationCost
  linarith only [mul_le_mul_of_nonneg_left (variation_bound h c w hq he) c.cost.le]

theorem μjet_difference (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (he : ε ≤ 1) :
    |w.μjet 0 0 q - 1| ≤ mCost B (C i) i * (distance ε (τ i) q + ε) := by
  have hm := μCost_pos c.cost i
  have hd := distance_nonneg c.pos (show q.1 ≤ τ i from hq.1.2)
  have hv := pressure_variation h c w.P (w.maps hq) 1 (by decide)
  have hv' : |w.μjet 0 0 q - w.μ (τ i,a i)| ≤
      variationCost (μCost B i) (μCost B i) * distance ε (τ i) q := by
    refine hv.trans ?_
    change μCost B i * |w.A q - a i| + μCost B i * ε^2 * (τ i - q.1) ≤ _
    unfold variationCost
    linarith only [mul_le_mul_of_nonneg_left (variation_bound h c w hq he) hm.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sq_le c.pos.le he) hm.le)
        (sub_nonneg.mpr (show q.1 ≤ τ i from hq.1.2))]
  refine ((abs_sub_le _ _ _).trans (add_le_add hv' (center_bound h c w))).trans ?_
  unfold mCost
  have hvp : 0 < variationCost (μCost B i) (μCost B i) := by unfold variationCost; positivity
  linarith only [mul_nonneg hvp.le c.pos.le,mul_nonneg (μCenter_pos c.cost (C i) i).le hd]

def finalCurve (B C : ℝ) (i : Family) :=
  curveCost (jCost B i) (jCost B i + |C|) (mCost B C i) (μCost B i) (timingData i).curvature

theorem derivative_errors (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (he : ε ≤ 1) :
    |w.Jα q| ≤ labelCost (jCost B i) (μCost B i) * distance ε (τ i) q ∧
    |w.Jαα q - (timingData i).curvature| ≤
      finalCurve B (C i) i * (distance ε (τ i) q + ε) := by
  have hj : |w.j 0 0 q| ≤ jCost B i * distance ε (τ i) q := by
    simpa only [show (0:ℕ)+1 = 1 by decide,w.hit.zero,sub_zero] using
      incoming_difference h c w hq he 0 (by decide)
  have ha : |w.j 1 0 q| ≤ jCost B i * distance ε (τ i) q := by
    simpa only [show (1:ℕ)+1 = 2 by decide,w.hit.stationary,sub_zero] using
      incoming_difference h c w hq he 1 (by decide)
  have hm := (μjet_bounds h c w hq 1 (by decide)).1
  have hn := (μjet_bounds h c w hq 2 (by decide)).1
  have up := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (a := distance ε (τ i) q) c.pos.le) (jCost_pos c.cost i).le
  constructor
  · exact (label_error w hq hj ha hm).trans_eq (by unfold labelCost; ring)
  refine curve_error w hq (timingData i).curvature_pos (hj.trans up) (ha.trans up)
    ?_ (μjet_difference h c w hq he) hm hn
  refine ((abs_sub_le _ _ _).trans (add_le_add (incoming_difference h c w hq he 2 (by decide))
    (contact_estimate h i w.ch).2)).trans ?_
  have hd := distance_nonneg c.pos (show q.1 ≤ τ i from hq.1.2)
  linarith only [up,mul_nonneg (abs_nonneg (C i)) hd,
    mul_le_mul_of_nonneg_right (le_abs_self (C i)) c.pos.le]

end GapEstimate
open GapEstimate

/-- Pointwise estimates at fixed pressure label. Here N is ∂α Z,
not a derivative with respect to a Cartesian coordinate. -/
structure Accuracy (ε η R L : ℝ) (U : Field) (τ a x : Family → ℝ) (i : Family)
    (w : Reference ε η R U τ a x i) (q : Point) : Prop where
  state : ‖w.Z q - rest‖ ≤ L*ε
  column : ‖w.N q - ε • (Pressure.slope i • column i rest)‖ ≤ L*ε^2
  residual : ‖w.V q‖ ≤ L*ε^3
  drift : |w.σ q| ≤ L*ε^2
  ray : |w.ray q.1| ≤ L*ε^2*(τ i-q.1)
  change : |w.μjet 0 0 q - 1| ≤ L*(distance ε (τ i) q + ε)
  first : |w.Jα q| ≤ L*distance ε (τ i) q
  second : |w.Jαα q - (timingData i).curvature| ≤ L*(distance ε (τ i) q + ε)
  time : |w.Jt q + ε*i.k| ≤ L*ε^2

/-- No terminal label, contact time or strip width occurs in the
choice of L. In particular the estimates hold for every admissible
reference, including every construction of the closed traces. -/
theorem uniform_accuracy (C : Family → ℝ) :
    ∃ L > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {η D r R T U τ a x},
      Ready ε η D r C T U τ a x → ∀ i (w : Reference ε η R U τ a x i)
      (q : Point), q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R →
        Accuracy ε η R L U τ a x i w q := by
  obtain ⟨K,B,hc⟩ := controlled
  obtain ⟨_,c₀⟩ := hc.exists
  choose W hW hw using fun i => weak_bound i c₀.cost
  choose P hP hp using fun i => Leading.lipschitz B i
  let f := fun i => labelCost (jCost B i) (μCost B i)
  let g := fun i => finalCurve B (C i) i
  let k := fun i => rateCost (P i) B (μCost B i)
  let L := fun i => max (max (max B (W i)) (max (P i) (μCost B i)))
    (max (max (mCost B (C i) i) (f i)) (max (g i) (k i)))
  have hL : ∀ i, 0 < L i := fun i =>
    lt_of_lt_of_le c₀.cost ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  let M := ∑ i, L i
  have hb : ∀ i, L i ≤ M := fun i =>
    Finset.single_le_sum (fun j _ => (hL j).le) (Finset.mem_univ i)
  refine ⟨M,(hL .leftFast).trans_le (hb _),?_⟩
  filter_upwards [hc,eventually_all.mpr hp,eventually_all.mpr hw,
    Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε c hs hv he η D r R T U τ a x h i w q hq
  have hb' := hb i
  simp only [L,max_le_iff] at hb'
  obtain ⟨⟨⟨hB,hV⟩,hN,hμ⟩,⟨hY,hf⟩,hg,hk⟩ := hb'
  have ht := sub_nonneg.mpr (show q.1 ≤ τ i from hq.1.2)
  have hd := distance_nonneg c.pos (show q.1 ≤ τ i from hq.1.2)
  have he' := add_nonneg hd c.pos.le
  obtain ⟨hu,hw'⟩ := incoming_state_bounds h c w.ch (w.maps hq)
  obtain ⟨hn,hj⟩ := Leading.estimate h c w hq he.2 (hs i)
  obtain ⟨h₁,h₂⟩ := derivative_errors h c w hq he.2
  obtain ⟨_,h₃,h₄⟩ := μjet_bounds h c w hq 0 (by decide)
  have h₅ := rate_error w hq
    (incoming_spacing_bounds h c w.ch (w.maps hq) 0 0 (by decide)).1
    (incoming_spacing_bounds h c w.ch (w.maps hq) 1 0 (by decide)).1
    (μjet_bounds h c w hq 1 (by decide)).1 h₃ h₄ hj
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right hB c.pos.le),
    hn.trans (mul_le_mul_of_nonneg_right hN (sq_nonneg _)),
    (hv i _ hu _ hw').trans (mul_le_mul_of_nonneg_right hV (pow_nonneg c.pos.le _)),
    h₄.trans (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)),
    (drift_bound h c w hq.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)) ht),
    (μjet_difference h c w hq he.2).trans (mul_le_mul_of_nonneg_right hY he'),
    h₁.trans (mul_le_mul_of_nonneg_right hf hd),
    h₂.trans (mul_le_mul_of_nonneg_right hg he'),
    h₅.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))⟩

end MHDFourCusp.Terminal
end
