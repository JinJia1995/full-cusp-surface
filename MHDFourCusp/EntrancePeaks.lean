import MHDFourCusp.EntranceMinimum

/-!
# The coefficient at every strongest compression

At a minimizing pressure label the quadratic part of the weight
is smaller by one power of ε. We can thus recover both the linear
part of the spacing and the signed vector at this moving point.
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


namespace Leading

def peakCost (i : Family) (L ρ : ℝ) :=
  (Leading.constant i L ρ * (width i L ρ + 1) + Leading.shift i L ρ * ‖coefficient i rest‖) / i.k

theorem peakCost_pos (i : Family) (hL : 0 < L) (ρ : ℝ) : 0 < peakCost i L ρ := by
  have hc := constant_pos i hL ρ
  have hw := width_pos i hL ρ
  have hs := shift_pos i hL ρ
  have hk := i.k_pos
  unfold peakCost
  positivity

theorem remove_quadratic {V W Z : State} {H k a A B : ℝ} (he : 0 < ε) (hH : 0 < H)
    (hk : 0 < k) (ha : 0 ≤ a) (hz : k • Z = W) (hb : a ≤ B*ε^2*H)
    (hp : ‖(ε*k*H+a) • V - ε • W‖ ≤ A*ε^2) :
    ‖H • V - Z‖ ≤ (A+B*‖Z‖)/k*ε := by
  have hx : (ε*k*H+a) • (H • V - Z) =
      H • ((ε*k*H+a) • V - ε • W) - a • Z := by
    rw [← hz]
    module
  have hm := mul_pos (mul_pos he hk) hH
  have h₀ := add_pos_of_pos_of_nonneg hm ha
  apply le_of_mul_le_mul_left _ hm
  calc
    _ ≤ (ε*k*H+a)*‖H • V - Z‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha) (norm_nonneg _)
    _ = ‖(ε*k*H+a) • (H • V - Z)‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos h₀]
    _ ≤ H*(A*ε^2) + B*ε^2*H*‖Z‖ := by
      rw [hx]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hH,abs_of_nonneg ha]
      exact add_le_add (mul_le_mul_of_nonneg_left hp hH.le)
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    _ = _ := by field_simp; ring

end Leading

def Peak (f : PressureRows.Chart) (ρ s : ℝ) (y : Y 2) (l : ℝ) :=
  Tube.Minimizes (spacingLine f s y) (ρ/4) l

namespace FourEntrances
open Leading
variable (h : FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
include h g hg

theorem peak_exists (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    ∃ l, Peak (actualChart u w ρ t) ρ s y l :=
  (g.slice hg h.threshold h.gain hs y).minimum

theorem peak (hs : s ∈ interior (Times ε τ i)) (y : Y 2)
    (hm : Peak (actualChart u w ρ t) ρ s y l) :
    let f := actualChart u w ρ t
    let z := f.graph (event s l y)
    (timingData i).curvature/2*l^2 ≤ Leading.shift i L ρ * ε^2*(τ i-s) ∧
    |f.J (event s l y) - ε*i.k*(τ i-s)| ≤ Leading.shift i L ρ * ε^2*(τ i-s) ∧
    ‖(τ i-s) • fderiv ℝ u.sol z db - coefficient i rest‖ ≤ peakCost i L ρ * ε := by
  let f := actualChart u w ρ t
  have hr := g.size.1
  have he := h.time.pos
  have ht := sub_pos.mpr (g.incoming _ (interior_subset hs)).2
  have hz : (0:ℝ) ∈ Tube.Labels (ρ/4) := abs_le.mp (by rw [abs_zero]; positivity)
  have hl := inner_label hr hm.1
  have h₀ := hm.2 0 hz
  obtain ⟨h₁,h₂⟩ := h.near_axis g hg hs hl y h₀
  have hc := (timingData i).curvature_pos
  refine ⟨h₂,?_,?_⟩
  · have hv := (abs_le.mp (h.gap_error g hg hs hl y h₀)).1
    have hw := (abs_le.mp (h.gap_error g hg hs (inner_label hr hz) y le_rfl)).2
    have hp := error_pos i hg.cost ρ
    have ha := mul_le_mul_of_nonneg_right h₁ (mul_pos hp (mul_pos he ht)).le
    rw [abs_zero] at hw
    unfold Leading.weight spacingLine at hv hw
    unfold spacingLine at h₀
    unfold Leading.shift
    have hi := mul_pos (mul_pos hp (pow_pos he 2)) ht
    have hn := mul_pos (width_pos i hg.cost ρ) hi
    apply abs_le.mpr
    constructor <;> linarith only [hv,hw,ha,hi,hn,h₀,
      mul_nonneg (half_pos hc).le (sq_nonneg l)]
  · have hp := constant_pos i hg.cost ρ
    have hx := h.profile g hg hs hl y
    refine remove_quadratic he ht i.k_pos (mul_nonneg (half_pos hc).le (sq_nonneg l))
      (signed_column i) h₂ (A := Leading.constant i L ρ * (width i L ρ + 1)) ?_
    exact hx.trans (by linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hp he).le])

theorem peak_last (y : Y 2) (hm : Peak (actualChart u w ρ t) ρ (τ i-ε^50) y l) :
    let f := actualChart u w ρ t
    let e := event (τ i-ε^50) l y
    (timingData i).curvature/2*l^2 ≤ Leading.shift i L ρ * ε^52 ∧
    |f.J e - i.k*ε^51| ≤ Leading.shift i L ρ * ε^52 ∧
    ‖ε^50 • fderiv ℝ u.sol (f.graph e) db - coefficient i rest‖ ≤ peakCost i L ρ * ε := by
  have hx := h.peak g hg (h.time.last i) y hm
  dsimp only at hx ⊢
  rw [sub_sub_cancel,show Leading.shift i L ρ * ε^2 * ε^50 =
    Leading.shift i L ρ * ε^52 by ring,show ε*i.k*ε^50 = i.k*ε^51 by ring] at hx
  exact hx

end FourEntrances
end MHDFourCusp.Terminal
end
