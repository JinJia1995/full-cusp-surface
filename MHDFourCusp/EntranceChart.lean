import MHDFourCusp.EntranceMetrics

/-!
# The perturbed pressure chart at a plane point

Every assertion here concerns the actual solution in the greatest
development. The pressure level at the center of a patch may have
changed. We identify its new value before inverting on a common
interval of labels.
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

open MHD.PressureRows (pressureX forward db)

def pressureLevel (u : Development (perturbedProblem ε ξ)) (w : Reference ε 1 R U τ a x i)
    (s : ℝ) (y : Y 2) (b : ℝ) :=
  row (denom i ε) (u.sol (w.base (s,b) y)) - w.origin

def rowCost (i : Family) := ‖row (Pressure.slope i)‖

theorem row_scale (i : Family) (he : 0 < ε) :
    ‖row (denom i ε)‖ = rowCost i / ε := by
  have hx : row (denom i ε) = ε⁻¹ • row (Pressure.slope i) := by
    rw [denom,row,row,mul_inv,smul_smul]
  rw [hx,div_eq_inv_mul]
  exact (norm_smul ε⁻¹ (row (Pressure.slope i))).trans (by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),rowCost])

structure Entered (u : Development (perturbedProblem ε ξ)) (d : Development (planeProblem ε))
    (w : Reference ε 1 R U τ a x i) (t : Selection i (w.ch.state (τ i,a i)) (denom i ε))
    (s b : ℝ) (y : Y 2) (N q : ℕ) : Prop extends CloseAt u d w (s,b) y N q where
  spacing : 0 < w.J (s,b)
  displacement : |pressureLevel u w s y b - b| ≤ rowCost i / ε * (ε^q/2)
  inverse : ∃ Φ : Divergence.Scalar,
    PressureRows.Chart.WithGap ⟨u.sol,Φ,t.e⟩ w.origin (w.base (s,b) y) t.δ ∧
    ContDiffAt ℝ ∞ Φ (event s (pressureLevel u w s y b) y) ∧
    w.J (s,b)/2 < PressureRows.D db Φ (event s (pressureLevel u w s y b) y) ∧
    PressureRows.D db Φ (event s (pressureLevel u w s y b) y) < 2*w.J (s,b)

variable {y : Y 2}

theorem level_eq (u : Development (perturbedProblem ε ξ)) (w : Reference ε 1 R U τ a x i)
    (t : Selection i (w.ch.state (τ i,a i)) (denom i ε)) (s b : ℝ) (y : Y 2) :
    forward u.sol t.e.ℓ w.origin (w.base (s,b) y) = event s (pressureLevel u w s y b) y := by
  rw [forward,t.branch.signed,pressureLevel,PressureRows.label,Window.base,long_event]
  unfold event db Divergence.dx
  module

theorem smooth_patch {g : PressureRows.Chart} {c : ℝ} {z : Space 2}
    (h : g.Patch c z) (hu : ContDiffAt ℝ ∞ g.u z) :
    ContDiffAt ℝ ∞ g.Φ (forward g.u g.e.ℓ c z) := by
  obtain ⟨ψ,hψ,hs⟩ := PressureRows.Chart.inverse_of_smooth g.e c (by decide) hu h.pressure_pos.ne'
  have he := h.unique (ψ := ψ) hs.continuousAt hψ.anchor hψ.coordinate
  exact hs.congr_of_eventuallyEq he.symm

set_option maxHeartbeats 260000 in
theorem Prepared.entered (h : Prepared N q ε D r R ρ L ζ F p P C T U τ a x d)
    (hN : 6 ≤ N) (hq : 2 ≤ q) (he : EntranceTime ε C τ) (hζ : 0 < ζ)
    (hε : price i ρ * ε < ζ) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hw : Reference.UniformLocal d w (fixedSelection i) t (R/4) ζ)
    (hu : Arrival N q F p T U u) (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ)
    (y : Y 2) : Entered u d w t s b y N q := by
  have hy := he.point hs hg.size.2 hb
  have ht := (he.control hs).1.2
  have hv := h.close he w hu hs hg.size.2 hb y
  have hd := (Reference.smooth_physical h.ready h.plane w hy ht y).1
  have hj := hg.price_bound he hs hb
  refine ⟨hv,hj.1,?_,?_⟩
  · have hn : row (denom i ε) (d.sol (w.base (s,b) y))-w.origin = b := by
      have h₀ := w.normalization hy
      rw [map_sub] at h₀
      rw [Window.base,(incoming_physical h.ready h.plane w hy ht y).2]
      exact h₀
    rw [pressureLevel,show row (denom i ε) (u.sol (w.base (s,b) y)) - w.origin - b =
        row (denom i ε) (u.sol (w.base (s,b) y) - d.sol (w.base (s,b) y)) from
          by rw [map_sub]; linarith only [hn],← Real.norm_eq_abs,← row_scale i he.pos]
    exact ((row _).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact hv.value hN) (norm_nonneg _))
  · have hnear := (hw.all _ hy ht).nearby he.pos he.small hζ
    have hm := hv.weighted_bound hN hd hq he.pos he.small (price_one i ρ) hj.1 hj.2
    have hsmall : price i ρ * ε^2 < ζ*ε := by
      rw [sq,← mul_assoc]
      exact mul_lt_mul_of_pos_right hε he.pos
    obtain ⟨Φ,hΦ,hlo,hhi⟩ := hnear.2 y u.sol _ (hv.smooth.of_le (by decide)) hv.equation
      (hm.trans_lt hsmall) w.origin
    have hf := smooth_patch (g := ⟨u.sol,Φ,t.e⟩) (c := w.origin) (z := w.base (s,b) y)
      hΦ.toPatch hv.smooth
    dsimp only at hf
    rw [level_eq u w t s b y] at hf hlo hhi
    exact ⟨Φ,hΦ,hf,hlo,hhi⟩

end MHDFourCusp.Terminal
end
