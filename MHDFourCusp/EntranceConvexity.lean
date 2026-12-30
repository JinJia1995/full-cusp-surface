import MHDFourCusp.EntranceDefect

/-!
# Strict increase of the numerator in the derivative of the spacing

At a stationary point this also controls the curvature. The third
physical derivative of the pressure difference occurs with the
fourth power of the old spacing. The bound thus remains uniform at
small spacing.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}


namespace Reading

def loss (i : Family) (ρ L : ℝ) :=
  (price i ρ)^4 + 3 * (price i ρ)^2 * (L*(ρ+1))

def Narrow (ε ρ L : ℝ) :=
  ∀ i, ε*loss i ρ L < (timingData i).curvature/4 ∧
    Leading.width i L ρ * ε < ρ/4

theorem narrow (hρ : 0 < ρ) (L : ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Narrow ε ρ L := by
  apply eventually_nhdsWithin_of_eventually_nhds
  unfold Narrow
  refine eventually_all.mpr fun i => ?_
  have hc := (timingData i).curvature_pos
  exact ((continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
    (show 0*loss i ρ L < (timingData i).curvature/4 by rw [zero_mul]; positivity)).and
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
    (show Leading.width i L ρ * 0 < ρ/4 by rw [mul_zero]; positivity))

theorem cost_bound {j k v u : ℝ} (he : 0 < ε) (hj : 0 < j) (hp : j ≤ price i ρ)
    (hk : |k| ≤ L*(ρ+1)) (hv : |v| ≤ ε) (hu : |u| ≤ ε) :
    |v*j^4 + u*3*j^2*k| ≤ ε * loss i ρ L := by
  have hx := hj.trans_le hp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos hj,abs_of_pos (by norm_num : (0:ℝ)<3)]
  have h₁ := mul_le_mul hv (pow_le_pow_left₀ hj.le hp 4) (by positivity) he.le
  have h₂ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hu
    (by norm_num : (0:ℝ) ≤ 3)) (pow_le_pow_left₀ hj.le hp 2) (by positivity) (by positivity))
    hk (abs_nonneg _) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by unfold loss; ring)

variable (h : FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
include h g hg

theorem positive (hn : Narrow ε ρ L) (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) (y : Y 2) :
    ∃ v > (timingData i).curvature/2, HasDerivAt (numerator u d w s y) v b := by
  have hy := g.box hs hb
  have he := h.time.pos
  have hj := hg.price_bound h.time hs hb
  have hk : |w.Jα (s,b)| ≤ L*(ρ+1) := by
    refine (hg.all _ hy).first.trans (mul_le_mul_of_nonneg_left ?_ hg.cost.le)
    refine add_le_add hb ?_
    exact (mul_le_of_le_one_right he.le (show τ i-s ≤ 1 by linarith only [hs.1])).trans h.time.small
  have ha := cost_bound he hj.1 hj.2 hk (small h g hs hb y (k := 3) le_rfl)
    (small h g hs hb y (k := 2) (by decide))
  have hc := (hg.curvature _ (Ioo_subset_Ioc_self (g.incoming _ hs)) _ hb).1
  rw [(w.J_label_twice hy).deriv] at hc
  refine ⟨w.Jαα (s,b) - (err u d w s y 3 b*w.J (s,b)^4 +
    err u d w s y 2 b*3*w.J (s,b)^2*w.Jα (s,b)),?_,?_⟩
  · linarith only [hc,(abs_le.mp ha).2,(hn i).1]
  · have hd := (w.Jα_label hy).sub
      ((derivative h g hs hb y 2).mul ((w.J_label hy).pow 3))
    refine hd.congr_deriv ?_
    simp only [fiber]
    norm_num
    ring

theorem increasing (hn : Narrow ε ρ L) (hs : s ∈ Times ε τ i) (y : Y 2) :
    StrictMonoOn (numerator u d w s y) (Icc (-ρ) ρ) := by
  have hd (b) (hb : b ∈ Icc (-ρ) ρ) := positive h g hg hn hs (abs_le.mpr hb) y
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun b hb => (hd b hb).choose_spec.2.continuousAt.continuousWithinAt) ?_
  intro b hb
  obtain ⟨v,hv,hdv⟩ := hd b (interior_subset hb)
  rw [hdv.deriv]
  exact (half_pos (timingData i).curvature_pos).trans hv

theorem interior_peak (hn : Narrow ε ρ L) (hs : s ∈ interior (Times ε τ i))
    (hm : Peak (actualChart u w ρ t) ρ s y l) : |l| < ρ/4 := by
  have hz : (0:ℝ) ∈ Tube.Labels (ρ/4) :=
    abs_le.mp (by rw [abs_zero]; exact (div_pos g.size.1 (by norm_num)).le)
  exact (h.near_axis g hg hs (inner_label g.size.1 hm.1) y (hm.2 _ hz)).1.trans_lt (hn i).2

theorem zero (hn : Narrow ε ρ L) (hs : s ∈ interior (Times ε τ i))
    (hm : Peak (actualChart u w ρ t) ρ s y l) :
    numerator u d w s y (oldLabel u w ρ s l y) = 0 := by
  let b := oldLabel u w ρ s l y
  have ht := interior_subset hs
  have ho := g.old ht (inner_label g.size.1 hm.1).le y
  have hx := ((g.points _ ht _ ho.1.le y).change (g.box ht ho.1.le)).1.continuousAt
  have hv := interior_peak h g hg hn hs hm
  have hb : ∀ᶠ v in 𝓝 b, |v| < ρ :=
    continuousAt_id.abs.eventually_lt continuousAt_const ho.1
  have hf : ∀ᶠ v in 𝓝 b, |pressureLevel u w s y v| < ρ/4 :=
    hx.abs.eventually_lt continuousAt_const (by rw [ho.2.1]; exact hv)
  have hloc : IsLocalMin (corrected u d w s y) b := by
    filter_upwards [hb,hf] with v h₁ h₂
    have hi : pressureLevel u w s y v ∈ Tube.Labels (ρ/4) := abs_le.mp h₂.le
    have he : pressureLevel u w s y b = l := ho.2.1
    rw [identity h g hs ho.1 (by rw [ho.2.1]; exact inner_label g.size.1 hm.1),
      identity h g hs h₁ (inner_label g.size.1 hi),he]
    exact hm.2 _ hi
  have hz := hloc.hasDerivAt_eq_zero (slope h g ht ho.1 y)
  exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 (denom_pos h g ht ho.1 y).ne')

theorem unique (hn : Narrow ε ρ L) (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    ∃! l, Peak (actualChart u w ρ t) ρ s y l := by
  obtain ⟨l,hl⟩ := h.peak_exists g hg hs y
  refine ⟨l,hl,fun b hb => ?_⟩
  have ht := interior_subset hs
  have hl' := g.old ht (inner_label g.size.1 hl.1).le y
  have hb' := g.old ht (inner_label g.size.1 hb.1).le y
  have he := (increasing h g hg hn ht y).injOn (abs_le.mp hb'.1.le)
    (abs_le.mp hl'.1.le) ((zero h g hg hn hs hb).trans (zero h g hg hn hs hl).symm)
  exact hb'.2.1.symm.trans ((congrArg (pressureLevel u w s y) he).trans hl'.2.1)

end Reading
end MHDFourCusp.Terminal
end
