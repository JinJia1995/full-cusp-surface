import MHDFourCusp.EntranceExpansion

/-!
# The leading vector of the perturbed physical gradient

The polynomial is evaluated in the perturbed label. Its time
argument is still the distance to the *plane* endpoint. The result
is uniform down to the entrance and does not assume a singular time
for the perturbed flow.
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

def vector (i : Family) : State := Pressure.slope i • column i rest

def constant (i : Family) (L ρ : ℝ) :=
  cost i L / lo i * (L + price i ρ + ‖vector i‖) + (L + price i ρ)

theorem constant_pos (i : Family) (hL : 0 < L) (ρ : ℝ) : 0 < constant i L ρ := by
  have hc := cost_pos i hL
  have hl := lo_pos i
  have hp : 0 < price i ρ := zero_lt_one.trans_le (price_one i ρ)
  unfold constant
  positivity

theorem transfer {V W : State} {A B m J M H : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 < m)
    (hJ : 0 < J) (hl : m*H ≤ J)
    (hg : |J-M| ≤ B*(|l|+ε)*H) (hn : ‖J • V - ε • W‖ ≤ A*ε^2) :
    ‖M • V - ε • W‖ ≤ (B/m * (A+‖W‖) + A)*ε*(|l|+ε) := by
  have h₁ : J*‖V‖ ≤ (A+‖W‖)*ε := by
    have h := norm_sub_norm_le (J • V) (ε • W)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hJ,abs_of_pos he] at h
    linarith only [h,hn,mul_le_mul_of_nonneg_left
      (pow_le_of_le_one he.le he' (by decide : (2:ℕ) ≠ 0)) hA]
  have h₂ : H*‖V‖ ≤ (A+‖W‖)*ε/m := by
    rw [le_div_iff₀ hm,mul_comm _ m,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans h₁
  rw [show M • V - ε • W = (M-J) • V + (J • V - ε • W) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
  refine (add_le_add (mul_le_mul_of_nonneg_right hg (norm_nonneg _)) hn).trans ?_
  rw [mul_assoc (B*_) H]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ B*(|l|+ε) by positivity)) _).trans ?_
  simp only [div_eq_mul_inv]
  linarith only [mul_nonneg (mul_nonneg hA he.le) (abs_nonneg l)]

end Leading

namespace FourEntrances
open Leading
variable (h : FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
include h g hg

theorem numerator (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) (y : Y 2) :
    ‖w.J (s,b) • fderiv ℝ u.sol (w.base (s,b) y) db - ε • vector i‖ ≤
      (L + price i ρ)*ε^2 := by
  have hy := g.box hs hb
  have ht := (g.incoming _ hs).2
  have hd := (Reference.smooth_physical h.ready h.plane w hy ht y).1
  have ha := (g.points s hs b hb y).toCloseAt.spatial h.order hd 0
  have hj := hg.price_bound h.time hs hb
  have he := h.time.pos
  have eq : w.J (s,b) • fderiv ℝ d.sol (w.base (s,b) y) db = w.N (s,b) :=
    gradient_eq h.ready h.plane.greatest w hy ht y
  have hv : dist (w.J (s,b) • fderiv ℝ u.sol (w.base (s,b) y) db) (w.N (s,b)) ≤
      price i ρ*ε^2 := by
    rw [← eq,dist_smul₀,Real.norm_eq_abs,abs_of_pos hj.1]
    have hq : 2 ≤ q := le_trans (by decide) h.gain
    exact mul_le_mul hj.2 (ha.trans ((half_le_self (pow_pos he q).le).trans
      (pow_le_pow_of_le_one he.le h.time.small hq))) dist_nonneg (hj.1.trans_le hj.2).le
  rw [← dist_eq_norm,add_comm L,add_mul]
  refine (dist_triangle _ (w.N (s,b)) _).trans (add_le_add hv ?_)
  rw [dist_eq_norm]
  exact (hg.all _ hy).column

theorem profile (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    let f := actualChart u w ρ t
    let z := f.graph (event s l y)
    ‖weight i ε (τ i-s) l • fderiv ℝ u.sol z db - ε • vector i‖ ≤
      Leading.constant i L ρ * ε * (|l|+ε) := by
  have ht := interior_subset hs
  have ho := g.old ht hl.le y
  have hp := hg.cost
  have hc : 0 < price i ρ := zero_lt_one.trans_le (price_one i ρ)
  obtain ⟨hv,he,_⟩ := g.at_level hs hl y
  have h₀ : (actualChart u w ρ t).graph (event s l y) =
      w.base (s,oldLabel u w ρ s l y) y := by
    rw [← he]; exact hv.center
  dsimp only
  rw [h₀]
  exact transfer h.time.pos h.time.small (add_pos hp hc).le (cost_pos i hp).le (lo_pos i)
    (hg.price_bound h.time ht ho.1.le).1 (hg.compare (g.incoming _ ht) ho.1.le).1
    (relative hg h.threshold h.gain ht (g.incoming _ ht) ho.1.le ho.2.2)
    (h.numerator g hg ht ho.1.le y)

omit h g hg in
theorem signed_column (i : Family) :
    i.k • coefficient i rest = vector i := by
  have hg := genuine_ne i initial_test.domain
  have hs := Pressure.slope_compression i
  rw [coefficient,vector,smul_smul]
  congr 1
  field_simp
  linarith only [hs]

theorem rescaled {a₀ : ℝ} (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2)
    (ha : l^2 = ε*(τ i-s)*a₀^2) (y : Y 2) :
    let f := actualChart u w ρ t
    let z := f.graph (event s l y)
    let m := i.k + (timingData i).curvature/2*a₀^2
    ‖(τ i-s) • fderiv ℝ u.sol z db - m⁻¹ • vector i‖ ≤
      Leading.constant i L ρ / m * (|l|+ε) := by
  let m := i.k + (timingData i).curvature/2*a₀^2
  have hm : 0 < m := by
    have hk := i.k_pos
    have hc := (timingData i).curvature_pos
    unfold m
    positivity
  have he := h.time.pos
  have hx := h.profile g hg hs hl y
  have hw : weight i ε (τ i-s) l = ε*m*(τ i-s) := by
    unfold Leading.weight m
    rw [ha]
    ring
  dsimp only at hx ⊢
  apply le_of_mul_le_mul_left _ (mul_pos he hm)
  rw [← Real.norm_of_nonneg (mul_pos he hm).le,← norm_smul,smul_sub,smul_smul,smul_smul,
    mul_inv_cancel_right₀ hm.ne',← hw]
  refine hx.trans_eq ?_
  rw [Real.norm_of_nonneg (mul_pos he hm).le]
  change _ = ε*m*(Leading.constant i L ρ / m * (|l|+ε))
  field_simp
  ring

theorem axis (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    let f := actualChart u w ρ t
    let z := f.graph (event s 0 y)
    ‖(τ i-s) • fderiv ℝ u.sol z db - coefficient i rest‖ ≤
      Leading.constant i L ρ / i.k * ε := by
  have hx := h.rescaled g hg (l := 0) (a₀ := 0) hs
    (by rw [abs_zero]; exact half_pos g.size.1) (by ring) y
  dsimp only at hx ⊢
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,abs_zero,zero_add,
    ← signed_column i, inv_smul_smul₀ i.k_pos.ne'] using hx

theorem last (y : Y 2) :
    let f := actualChart u w ρ t
    let z := f.graph (event (τ i-ε^50) 0 y)
    ‖ε^50 • fderiv ℝ u.sol z db - coefficient i rest‖ ≤
      Leading.constant i L ρ / i.k * ε := by
  have hx := h.axis g hg (h.time.last i) y
  rwa [sub_sub_cancel] at hx

end FourEntrances
end MHDFourCusp.Terminal
end
