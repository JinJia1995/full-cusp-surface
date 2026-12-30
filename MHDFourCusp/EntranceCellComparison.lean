import MHDFourCusp.EntranceCellJet

/-!
# Comparison at the same physical point

The reference residual is O(ε³). We first compare in units J/ε,
then undo the weight on the residual. Taking q ≥ 54 makes the loss
from this last step harmless throughout the entrance strip.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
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


open MHD.PressureRows (Eigen CartesianJet SpatialJet atJet complete input tilt pressureX
  pressureY complete_b complete_y)
open MHD.PressureWord (Q pack)

def planeState (w : Reference ε 1 R U τ a x i) (v : PlaneEquations.Point) : Q :=
  (w.Z v,(w.J v,0),w.V v,0)

theorem read_plane (he : 0 < ε) (w : Reference ε 1 R U τ a x i)
    {v : PlaneEquations.Point}
    (hv : v ∈ outgoing (Ioc ((Linearized.timingData i).time ε-1) (τ i)) R)
    (hj : 0 < w.J v) (hn : dist (w.Z v) rest < (fixedSelection i).r)
    {q : CartesianJet} (hq : weighted (w.J v) q = w.spatial v) :
    readJet i (weighted (w.J v/ε) q) = convert ε (w.J v) (planeState w v) := by
  let a := fixedSelection i
  let y := weighted (w.J v/ε) q
  have hy : y = (w.Z v,ε⁻¹ • w.N v,0) := by
    rw [show y = _ from PressureRows.weighted_div (w.J v) q,hq,Window.spatial]
    simp only [Prod.smul_mk,smul_zero]
  have hx : pressureX a.e.ℓ (complete y) = 1 := by
    rw [pressureX,complete_b,hy,a.branch.signed,map_smul]
    change ε⁻¹ * ((slope i)⁻¹ * w.N v p) = 1
    rw [w.N_pressure hv,denom]
    field_simp [slope_ne i]
  have ht : tilt a.e.ℓ (complete y) = 0 := by
    funext j
    simp only [tilt,pressureY,complete_y,hy,Pi.zero_apply,map_zero,neg_zero,zero_div]
  have ha : input a.e.ℓ (complete y) = (w.Z v,0) :=
    Prod.ext (by change y.1 = _; rw [hy]) ht
  have hr : ε⁻¹ • w.N v - a.e.vector (w.Z v,0) = (w.J v/ε) • w.V v := by
    have hd : normalized i (w.Z v) (row (denom i ε)) =
        ε • normalized i (w.Z v) (row (slope i)) := normalized_scale _ _ _ _
    rw [w.N_eq hv,hd,(a.flat _ hn).2,smul_add,inv_smul_smul₀ he.ne',
      add_sub_cancel_left,smul_smul,div_eq_inv_mul]
  change pack (atJet a.e (complete y)) = _
  simp only [pack,atJet,hx,ht,ha]
  simp only [complete_b,complete_y,hy,Pi.zero_apply,
    inv_one,one_smul,zero_smul,add_zero,convert,planeState,Prod.smul_mk,smul_zero,
    inv_mul_cancel₀ hj.ne',hr]
  rfl

theorem weighted_error {v : PlaneEquations.Point} {y : Y 2} {n : ℕ} {M : ℝ}
    (g : CloseAt u d w v y N q) (hN : 6 ≤ N) (hd : ContDiffAt ℝ ∞ d.sol (w.base v y))
    (hq : n + 1 ≤ q) (he : 0 < ε) (hs : ε ≤ 1) (hm : 1 ≤ M)
    (hj : 0 < w.J v) (hb : w.J v ≤ M) :
    dist (weighted (w.J v/ε) (jetAt u.sol (w.base v y)))
      (weighted (w.J v/ε) (jetAt d.sol (w.base v y))) ≤ M * ε^n := by
  have hv : ε^q/2 ≤ ε^(n+1) :=
    (half_le_self (pow_pos he q).le).trans (pow_le_pow_of_le_one he.le hs hq)
  have ha (j : Fin 3) : dist ((w.J v/ε) • fderiv ℝ u.sol (w.base v y) (Divergence.dx j))
      ((w.J v/ε) • fderiv ℝ d.sol (w.base v y) (Divergence.dx j)) ≤ M * ε^n := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (div_pos hj he)]
    refine (mul_le_mul (div_le_div_of_nonneg_right hb he.le) ((g.spatial hN hd j).trans hv)
      dist_nonneg (div_nonneg (zero_le_one.trans hm) he.le)).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring
  simp only [weighted,jetAt,Prod.dist_eq,max_le_iff]
  refine ⟨((g.value hN).trans hv).trans ((pow_le_pow_of_le_one he.le hs (Nat.le_succ n)).trans
    (le_mul_of_one_le_left (pow_pos he _).le hm)),ha 0,?_⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hm) (pow_pos he n).le)).mpr
  intro j
  rw [Pi.sub_apply,← dist_eq_norm]
  exact ha j.succ

def firstCost (i : Family) (L ρ M : ℝ) := M * (price i ρ + L)

/-- At the entrance the lower bound for J/ε is a constant times ε⁵⁰. -/
def floor (i : Family) := 3*i.k/8

theorem floor_pos (i : Family) : 0 < floor i := by
  unfold floor
  have := i.k_pos
  positivity

theorem floor_bound (h : EntranceTime ε C τ) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) :
    floor i * ε^50 ≤ w.J (s,b)/ε := by
  rw [le_div_iff₀ h.pos]
  refine le_trans ?_ (hg.shape s (Ioo_subset_Ioc_self (h.control hs).1) b hb).1
  have hk := i.k_pos
  have he := h.pos
  have hc := (Linearized.timingData i).curvature_pos
  unfold floor
  linarith only [mul_le_mul_of_nonneg_left hs.2 (mul_pos he hk).le,
    mul_nonneg hc.le (sq_nonneg b)]

end MHDFourCusp.Terminal.EntranceCell
end
