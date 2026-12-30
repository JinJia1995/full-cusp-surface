import MHDFourCusp.EntranceCellCurvature

/-!
# The second derivative of the new pressure spacing

At the old label b write a for the derivative of the new label.
The slope in the new coordinate is the numerator divided by a³.
Differentiating this relation gives a⁴ times the new curvature,
plus the slope error estimated in EntranceCellCurvature.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.Reading
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open EntranceCell (chart)
open MHD.Linearized (timingData)
variable {y : Y 2}
variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t)
  (hg : PlaneGap ε 1 R ρ L U τ a x i w)

include h g

theorem second_relation (hs : s ∈ interior (Times ε τ i))
    (hb : |b| < ρ) (hl : |l| < ρ/2) (he : pressureLevel u w s y b = l) :
    let v := err u d w s y
    let f := actualChart u w ρ t
    let J := w.J (s,b)
    let k := w.Jα (s,b)
    let a := jac u d w s y b
    w.Jαα (s,b) - (v 3 b*J^4 + v 2 b*3*J^2*k) =
      second f (event s l y)*a^4 + first f (event s l y)*3*a^2*(v 2 b*J^2 + v 1 b*k) := by
  intro v f J k a
  have ht := interior_subset hs
  have hy := g.box ht hb.le
  have hd := label_derivative h g ht hb y
  have hf : HasDerivAt (fun z => first f (event s z y))
      (second f (event s l y)) (pressureLevel u w s y b) := by
    rw [he]
    exact along (smooth_first (g.at_level hs hl y).2.2.1)
  have hj : HasDerivAt (jac u d w s y) (v 2 b*J^2 + v 1 b*k) b := by
    have hh := ((derivative h g ht hb.le y 1).mul (w.J_label hy)).const_add 1
    refine hh.congr_deriv ?_
    simp only [v,J,k,fiber]
    ring
  have hn : HasDerivAt (numerator u d w s y)
      (w.Jαα (s,b) - (v 3 b*J^4 + v 2 b*3*J^2*k)) b := by
    have hh := (w.Jα_label hy).sub
      ((derivative h g ht hb.le y 2).mul ((w.J_label hy).pow 3))
    refine hh.congr_deriv ?_
    simp only [v,J,k,fiber]
    norm_num
    ring
  have h₁ : numerator u d w s y =ᶠ[𝓝 b] fun z =>
      first f (event s (pressureLevel u w s y z) y) * (jac u d w s y z)^3 := by
    filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const hb,
      hd.continuousAt.abs.eventually_lt continuousAt_const (by rw [he]; exact hl)] with z hz hz'
    exact relation h g hs hz hz'
  have heq := hn.unique (((hf.comp b hd).mul (hj.pow 3)).congr_of_eventuallyEq h₁)
  simp only [Function.comp_apply,he] at heq
  exact heq.trans (by unfold a; norm_num; ring)

include hg

theorem second_estimate (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    let b := oldLabel u w ρ s l y
    |PressureWord.Hierarchy.curvature (chart u w ρ) (event s l y) - w.Jαα (s,b)| ≤
      ε * curvPrice i ρ L := by
  intro b
  have ht := interior_subset hs
  have ho := g.old ht hl.le y
  have hb : |b| < ρ := ho.1
  have hy := g.box ht hb.le
  have he := h.time.pos
  have hj := hg.price_bound h.time ht hb.le
  have hk : |w.Jα (s,b)| ≤ L*(ρ+1) := by
    refine (hg.all _ hy).first.trans (mul_le_mul_of_nonneg_left ?_ hg.cost.le)
    refine add_le_add hb.le ?_
    exact (mul_le_of_le_one_right he.le (show τ i-s ≤ 1 by linarith only [ht.1])).trans h.time.small
  have hv := (g.points _ ht _ hb.le y).change hy
  have ha : 1/2 < jac u d w s y b ∧ jac u d w s y b < 2 := by
    rw [jac,ratio h g ht hb y]
    exact hv.2
  have hc := hg.curvature _ (Ioo_subset_Ioc_self (g.incoming _ ht)) _ hb.le
  rw [(w.J_label_twice hy).deriv] at hc
  have hu : |w.Jαα (s,b)| ≤ 5*(timingData i).curvature/4 := by
    rw [abs_of_pos (by linarith only [hc.1,(timingData i).curvature_pos] : 0 < w.Jαα (s,b))]
    exact hc.2
  have he₁ := small h g ht hb.le y (k := 1) (by decide)
  have he₂ := small h g ht hb.le y (k := 2) (by decide)
  have he₃ := small h g ht hb.le y (k := 3) le_rfl
  rw [same_curvature hs hl y t]
  exact curvature_error ha.1 (jac_power he hj.1 hj.2 ha.1 ha.2 he₁ rfl) hu
    (cost_bound he hj.1 hj.2 hk he₃ he₂)
    (slope_error he h.time.small hj.1 hj.2 hk ha.1 ha.2 he₂ he₁ (at_old h g hs hl y))
    (second_relation h g hs hb hl ho.2.1)

theorem convex (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2)
    (ha : ε * curvPrice i ρ L ≤ (timingData i).curvature/4) :
    PressureWord.Hierarchy.curvature (chart u w ρ) (event s l y) ∈
      Icc ((timingData i).curvature/2) (2*(timingData i).curvature) := by
  have ht := interior_subset hs
  have ho := g.old ht hl.le y
  have hc := hg.curvature _ (Ioo_subset_Ioc_self (g.incoming _ ht)) _ ho.1.le
  rw [(w.J_label_twice (g.box ht ho.1.le)).deriv] at hc
  have hx := abs_le.mp ((second_estimate h g hg hs hl y).trans ha)
  constructor <;> linarith only [hc.1,hc.2,hx.1,hx.2,(timingData i).curvature_pos]

end MHDFourCusp.Terminal.Reading
end
