import MHDFourCusp.ClockVariationBound
import MHDFourCusp.ClockVariationPaths
import MHDFourCusp.ClockVariationWeight

/-!
# Pointwise time derivative throughout the entrance strip

At every pressure label the physical point is read on the plane
chart first. Both spatial formulas use the same reference spacing J.
The lower cutoff on the strip allows the two spatial formulas to be
compared even where the plane pressure Hessian is large.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

def allowance (i : Family) (L ρ : ℝ) :=
  budget (Pressure.slope i) (lo i) (price i ρ) L ρ

def constant (i : Family) (L ρ M : ℝ) :=
  cost (Pressure.slope i) M (allowance i L ρ) (L + i.k) + L

theorem allowance_pos (i : Family) (hL : 0 < L) (hρ : 0 < ρ) : 0 < allowance i L ρ :=
  budget_pos _ (lo_pos i) (zero_lt_one.trans_le (price_one i ρ)) hL hρ

theorem constant_pos (i : Family) (hL : 0 < L) (hρ : 0 < ρ) {M : ℝ} (hM : 0 < M) :
    0 < constant i L ρ M :=
  add_pos (cost_pos _ hM (allowance_pos i hL hρ) (add_pos hL i.k_pos)) hL

theorem uniform (i : Family) : ∃ δ M, Control (limitJet i) δ M := by
  refine control ?_ ?_
  · change rest p ≠ 0
    norm_num
  rw [limit_pressure]
  exact slope_ne i

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
include h g hg

theorem tensor_error (hs : s ∈ Times ε τ i) (hb : |b| < ρ) (y : Y 2) (j : Fin 3) :
    let J := w.J (s,b)
    (ε^28 + J * ε^27) * |tensor ε J d.sol (w.base (s,b) y) j p| ≤
      allowance i L ρ * ε^2 := by
  have he := h.time.pos
  have ht := g.incoming _ hs
  have h₁ : 3*ε^51/4 ≤ ε*(τ i-s) := by
    linarith only [mul_le_mul_of_nonneg_left hs.2 he.le]
  have h₂ : ε*(τ i-s) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr ht.2.le) h.time.small).trans
      (by linarith only [hs.1])
  exact weighted_error he h.time.small (lo_pos i) hg.cost
    (zero_lt_one.trans_le (price_one i ρ)) (hg.price_bound h.time hs hb.le).1 h₁ h₂
    (hg.compare ht hb.le).1 hb.le (hg.all _ (g.box hs hb.le)).first
    (plane_hessian h g hs hb y j)

theorem rate {δ M : ℝ} (hc : Control (limitJet i) δ M)
    (hε : allowance i L ρ * ε^2 + L * ε < δ)
    (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    |PressureRows.D Divergence.dt (actualChart u w ρ t).J (event s l y) + ε*i.k| ≤
      constant i L ρ M * ε^2 := by
  let b := oldLabel u w ρ s l y
  let J := w.J (s,b)
  let z := w.base (s,b) y
  have ht := interior_subset hs
  have hb : |b| < ρ := (g.old ht hl.le y).1
  have hy := g.box ht hb.le
  have he := h.time.pos
  have hu := h.time.small
  have hj := hg.price_bound h.time ht hb.le
  have hd := (Reference.smooth_physical h.ready h.plane w hy (g.incoming _ ht).2 y).1
  obtain ⟨hf,hq⟩ := close_columns (g.points s ht b hb.le y).toCloseAt hd
    h.order h.gain he hu hj.1
  obtain ⟨h₁,h₂⟩ := jet_bound (Pressure.slope i) he hu (lo_pos i) hg.cost g.size.1 hj.1 hj.2
  have h₃ := plane_near h g hg ht hb.le y
  have h₄ : dist (jet ε J u.sol z) (limitJet i) < δ :=
    (dist_triangle _ (jet ε J d.sol z) _).trans_lt
      ((add_le_add (hf.trans h₁) h₃).trans_lt hε)
  have h₅ : dist (jet ε J d.sol z) (limitJet i) < δ :=
    h₃.trans_lt ((le_add_of_nonneg_left
      (mul_nonneg (allowance_pos i hg.cost g.size.1).le (sq_nonneg _))).trans_lt hε)
  have h₆ := (hg.all _ hy).time
  have h₇ : |w.Jt (s,b)| ≤ L + i.k := by
    rw [show w.Jt (s,b) = (w.Jt (s,b) + ε*i.k) - ε*i.k by ring]
    refine (abs_sub _ _).trans (add_le_add (h₆.trans (mul_le_of_le_one_right hg.cost.le
      (pow_le_one₀ he.le hu))) ?_)
    rw [abs_of_pos (mul_pos he i.k_pos)]
    exact mul_le_of_le_one_left i.k_pos.le hu
  have hv := compare hc he hu h₄ h₅ (actual_law g he hs hl y)
    (plane_law h g hs hb.le y) h₇ (hf.trans h₁)
    (fun j => (mul_le_mul_of_nonneg_right hf (abs_nonneg _)).trans
      (tensor_error h g hg ht hb y j)) (fun j k => (hq j k).trans h₂)
  rw [constant,add_mul,← sub_neg_eq_add]
  refine (abs_sub_le _ (w.Jt (s,b)) _).trans (add_le_add hv ?_)
  rwa [sub_neg_eq_add]

end MHDFourCusp.Terminal.ClockVariation
end
