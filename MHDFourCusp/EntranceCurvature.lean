import MHDFourCusp.EntranceConvexity

/-!
# Curvature in the perturbed pressure label

At a critical point the second derivative transforms with the fourth
power of the change of label. This gives a lower bound independent of
the size of the minimum itself.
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
open MHD.PressureRows (D)

def first (f : PressureRows.Chart) := PressureRows.D db f.J
def second (f : PressureRows.Chart) := PressureRows.D db (first f)

theorem smooth_D {φ : Divergence.Scalar} {z : Space 2} (h : ContDiffAt ℝ ∞ φ z) :
    ContDiffAt ℝ ∞ (PressureRows.D db φ) z :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem smooth_first {f : PressureRows.Chart} {z : Space 2} (h : ContDiffAt ℝ ∞ f.Φ z) :
    ContDiffAt ℝ ∞ (first f) z := smooth_D (smooth_D h)

theorem along {φ : Divergence.Scalar} (hd : ContDiffAt ℝ ∞ φ (event s l y)) :
    HasDerivAt (fun z => φ (event s z y)) (PressureRows.D db φ (event s l y)) l :=
  (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt l (event_label s l y)

def jac (u : Development (perturbedProblem ε ξ)) (d : Development (planeProblem ε))
    (w : Reference ε 1 R U τ a x i) (s : ℝ) (y : Y 2) (b : ℝ) :=
  1 + err u d w s y 1 b * w.J (s,b)

variable (h : FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
include h g

theorem label_derivative (hs : s ∈ Times ε τ i) (hb : |b| < ρ) (y : Y 2) :
    HasDerivAt (pressureLevel u w s y) (jac u d w s y b) b := by
  rw [jac,ratio h g hs hb y]
  exact ((g.points _ hs _ hb.le y).change (g.box hs hb.le)).1

theorem relation (hs : s ∈ interior (Times ε τ i)) (hb : |b| < ρ)
    (hl : |pressureLevel u w s y b| < ρ/2) :
    numerator u d w s y b =
    first (actualChart u w ρ t) (event s (pressureLevel u w s y b) y) * jac u d w s y b ^ 3 := by
  have ht := interior_subset hs
  have hd := label_derivative h g ht hb y
  have hj := smooth_D (g.at_level hs hl y).2.2.1
  have hx := (along hj).comp b hd
  have he : corrected u d w s y =ᶠ[𝓝 b]
      (spacingLine (actualChart u w ρ t) s y ∘ pressureLevel u w s y) := by
    filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const hb,
      hd.continuousAt.abs.eventually_lt continuousAt_const hl] with v h₁ h₂
    exact identity h g hs h₁ h₂
  have ha := (slope h g ht hb y).unique (hx.congr_of_eventuallyEq he)
  rw [div_eq_iff (pow_ne_zero 2 (denom_pos h g ht hb y).ne')] at ha
  rw [ha,first,jac,PressureRows.Chart.J]
  ring

theorem at_old (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    let b := oldLabel u w ρ s l y
    numerator u d w s y b =
      first (actualChart u w ρ t) (event s l y) * jac u d w s y b ^ 3 := by
  have ho := g.old (interior_subset hs) hl.le y
  dsimp only
  rw [relation h g hs ho.1 (y := y) (by rw [ho.2.1]; exact hl),ho.2.1]

include hg

theorem stationary (hn : Narrow ε ρ L) (hs : s ∈ interior (Times ε τ i))
    (hl : |l| < ρ/2) (y : Y 2) :
    first (actualChart u w ρ t) (event s l y) = 0 ↔ Peak (actualChart u w ρ t) ρ s y l := by
  have ht := interior_subset hs
  have ho := g.old ht hl.le y
  have hr := at_old h g hs hl y
  dsimp only at hr
  constructor
  · intro hf
    obtain ⟨m,hm⟩ := h.peak_exists g hg hs y
    have hm' := g.old ht (inner_label g.size.1 hm.1).le y
    rw [hf,zero_mul] at hr
    have he := (increasing h g hg hn ht y).injOn (abs_le.mp ho.1.le)
      (abs_le.mp hm'.1.le) (hr.trans (zero h g hg hn hs hm).symm)
    have hh := ho.2.1.symm.trans ((congrArg (pressureLevel u w s y) he).trans hm'.2.1)
    rwa [hh]
  · intro hm
    have hz := hr.symm.trans (zero h g hg hn hs hm)
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero 3 (denom_pos h g ht ho.1 y).ne')

theorem curvature (hn : Narrow ε ρ L) (hs : s ∈ interior (Times ε τ i))
    (hm : Peak (actualChart u w ρ t) ρ s y l) :
    (timingData i).curvature/32 < second (actualChart u w ρ t) (event s l y) := by
  let b := oldLabel u w ρ s l y
  let f := actualChart u w ρ t
  have ht := interior_subset hs
  have hl := inner_label g.size.1 hm.1
  have ho := g.old ht hl.le y
  have he : pressureLevel u w s y b = l := ho.2.1
  have hd := label_derivative h g ht ho.1 y
  have ha : HasDerivAt (fun v => first f (event s v y))
      (second f (event s l y)) (pressureLevel u w s y b) := by
    rw [he]
    exact along (smooth_first (g.at_level hs hl y).2.2.1)
  have hj : DifferentiableAt ℝ (jac u d w s y) b :=
    (((derivative h g ht ho.1.le y 1).mul
      (w.J_label (g.box ht ho.1.le))).const_add 1).differentiableAt
  have hp := (ha.comp b hd).mul (hj.hasDerivAt.pow 3)
  have hf : numerator u d w s y =ᶠ[𝓝 b] fun v =>
      first f (event s (pressureLevel u w s y v) y) * (jac u d w s y v)^3 := by
    filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const ho.1,
      hd.continuousAt.abs.eventually_lt continuousAt_const (by rw [he]; exact hl)] with v hv hv'
    exact relation h g hs hv hv'
  obtain ⟨v,hv,hv'⟩ := positive h g hg hn ht ho.1.le y
  have heq := hv'.unique (hp.congr_of_eventuallyEq hf)
  have hz : first f (event s l y) = 0 := (stationary h g hg hn hs hl y).mpr hm
  have hw : v = second f (event s l y) * jac u d w s y b ^ 4 := by
    simp only [Function.comp_apply,he,hz,zero_mul,add_zero] at heq
    exact heq.trans (by ring)
  have h₁ : 0 < jac u d w s y b := denom_pos h g ht ho.1 y
  have h₂ : jac u d w s y b < 2 := by
    rw [jac,ratio h g ht ho.1 y]
    exact ((g.points _ ht _ ho.1.le y).change (g.box ht ho.1.le)).2.2
  have h₃ : jac u d w s y b ^ 4 ≤ 16 :=
    (pow_le_pow_left₀ h₁.le h₂.le 4).trans_eq (by norm_num)
  apply lt_of_mul_lt_mul_right _ (pow_pos h₁ 4).le
  rw [← hw]
  linarith only [hv,mul_le_mul_of_nonneg_left h₃ (timingData i).curvature_pos.le]

end Reading
end MHDFourCusp.Terminal
end
