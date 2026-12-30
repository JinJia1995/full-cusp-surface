import MHDFourCusp.EntrancePeriodic

/-!
# The pressure reading error and its spatial derivatives

The difference of the two solutions is differentiated in physical
coordinates before pulling back to the old label. Each derivative
with respect to the old label then contributes a factor of the old
spacing. In particular no inverse spacing occurs.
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

def xword : (k : ℕ) → Word k
  | 0 => fun _ => 0
  | k+1 => CartesianEnergy.appendWord (xword k) [0]

def err (u : Development (perturbedProblem ε ξ)) (d : Development (planeProblem ε))
    (w : Reference ε 1 R U τ a x i) (s : ℝ) (y : Y 2) (k : ℕ) (b : ℝ) :=
  row (denom i ε) (spaceJet (xword k) (u.sol-d.sol) (w.base (s,b) y))

theorem err_step (k : ℕ) (z : Space 2) (V : Divergence.Field) :
    spaceJet (xword (k+1)) V z = fderiv ℝ (spaceJet (xword k) V) z db := by
  rw [xword,← CartesianEnergy.step_spaceJet]
  rfl

def corrected (u : Development (perturbedProblem ε ξ)) (d : Development (planeProblem ε))
    (w : Reference ε 1 R U τ a x i) (s : ℝ) (y : Y 2) (b : ℝ) :=
  w.J (s,b)/(1 + err u d w s y 1 b*w.J (s,b))

def numerator (u : Development (perturbedProblem ε ξ)) (d : Development (planeProblem ε))
    (w : Reference ε 1 R U τ a x i) (s : ℝ) (y : Y 2) (b : ℝ) :=
  w.Jα (s,b) - err u d w s y 2 b * w.J (s,b)^3

variable (h : FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t)
include h g

theorem small (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) (y : Y 2) {k : ℕ} (hk : k ≤ 3) :
    |err u d w s y k b| ≤ ε := by
  have hn := h.order
  have he := h.time.pos
  have hx := (g.points _ hs _ hb y).small k (by omega) (xword k)
  unfold err
  rw [← Real.norm_eq_abs]
  refine ((row _).le_opNorm _).trans ?_
  rw [row_scale i he]
  refine ((mul_le_mul_of_nonneg_left hx (div_nonneg (norm_nonneg _) he.le)).trans
    (h.threshold.error h.gain i)).trans ?_
  exact (half_le_self (pow_pos he 26).le).trans
    (pow_le_of_le_one he.le h.time.small (by decide : (26:ℕ) ≠ 0))

theorem derivative (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) (y : Y 2) (k : ℕ) :
    HasDerivAt (err u d w s y k) (err u d w s y (k+1) b * w.J (s,b)) b := by
  have hy := g.box hs hb
  have hc := (g.points _ hs _ hb y).smooth.sub (Reference.smooth_physical
    h.ready h.plane w hy (g.incoming _ hs).2 y).1
  have hv := (CartesianEnergy.spaceJet_smooth (xword k) hc).differentiableAt (by simp)
  have hd := (row (denom i ε)).hasFDerivAt.comp_hasDerivAt b
    (hv.hasFDerivAt.comp_hasDerivAt b (base_derivative hy w y))
  rw [map_smul,map_smul,smul_eq_mul,mul_comm] at hd
  unfold err
  rw [err_step]
  exact hd

theorem reading (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) (y : Y 2) :
    pressureLevel u w s y b = b + err u d w s y 0 b := by
  have hy := g.box hs hb
  have hr : row (denom i ε) (d.sol (w.base (s,b) y))-w.origin = b := by
    have h₀ := w.normalization hy
    rw [map_sub] at h₀
    rw [Window.base,(incoming_physical h.ready h.plane w hy (g.incoming _ hs).2 y).2]
    exact h₀
  unfold err pressureLevel
  rw [CartesianEnergy.spaceJet_zero,Pi.sub_apply,map_sub]
  linarith only [hr]

theorem ratio (hs : s ∈ Times ε τ i) (hb : |b| < ρ) (y : Y 2) :
    1 + err u d w s y 1 b * w.J (s,b) =
      w.J (s,b)*pressureX t.e.ℓ (jetAt u.sol (w.base (s,b) y)) := by
  have hd := (hasDerivAt_id' b).add (derivative h g hs hb.le y 0)
  have he : pressureLevel u w s y =ᶠ[𝓝 b] (fun a => a+err u d w s y 0 a) :=
    (continuousAt_id.abs.eventually_lt continuousAt_const hb).mono fun a ha =>
      reading h g hs ha.le y
  exact (hd.congr_of_eventuallyEq he).unique
    ((g.points _ hs _ hb.le y).change (g.box hs hb.le)).1

theorem denom_pos (hs : s ∈ Times ε τ i) (hb : |b| < ρ) (y : Y 2) :
    0 < 1 + err u d w s y 1 b * w.J (s,b) := by
  rw [ratio h g hs hb y]
  exact (by norm_num : (0:ℝ) < 1/2).trans
    ((g.points _ hs _ hb.le y).change (g.box hs hb.le)).2.1

theorem identity (hs : s ∈ interior (Times ε τ i)) (hb : |b| < ρ)
    (hl : |pressureLevel u w s y b| < ρ/2) :
    corrected u d w s y b =
      spacingLine (actualChart u w ρ t) s y (pressureLevel u w s y b) := by
  have ht := interior_subset hs
  have ho := g.old ht hl.le y
  have h₀ := (g.levels ht y).strict.injOn (abs_le.mp ho.1.le) (abs_le.mp hb.le) ho.2.1
  obtain ⟨hv,he,_⟩ := g.at_level hs hl y
  rw [h₀] at hv he
  have ha := hv.spacing (hv.smooth_at.differentiableAt (by decide)) hv.pressure_pos.ne'
  have hn := (g.points _ ht _ hb.le y).spacing
  change (actualChart u w ρ t).J (forward u.sol t.e.ℓ w.origin (w.base (s,b) y)) =
    (pressureX t.e.ℓ (jetAt u.sol (w.base (s,b) y)))⁻¹ at ha
  rw [he] at ha
  rw [corrected,spacingLine,ha,ratio h g ht hb y,div_eq_mul_inv,mul_inv,
    ← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]

theorem slope (hs : s ∈ Times ε τ i) (hb : |b| < ρ) (y : Y 2) :
    HasDerivAt (corrected u d w s y)
      (numerator u d w s y b / (1+err u d w s y 1 b*w.J (s,b))^2) b := by
  have hj := w.J_label (g.box hs hb.le)
  have he := derivative h g hs hb.le y 1
  have hp := denom_pos h g hs hb y
  refine (hj.div (((he.mul hj).const_add 1)) hp.ne').congr_deriv ?_
  simp only [numerator,fiber]
  ring

end Reading
end MHDFourCusp.Terminal
end
