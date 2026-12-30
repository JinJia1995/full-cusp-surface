import MHDFourCusp.ClockVariationJets
import MHDFourCusp.EntranceCoefficient

/-!
# Spatial comparison at the plane pressure label

The first jet with weight J/ε approaches a fixed jet on the whole
strip. Its pressure column is constant. Differentiating that column
with respect to the plane label gives the required Hessian bound.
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

def limitJet (i : Family) : Jet :=
  (fun k => rest k, fun j k => if j = 0 then Leading.vector i k else 0)

theorem limit_pressure (i : Family) : (limitJet i).2 0 p = Pressure.slope i := by
  change (Pressure.slope i • column i rest) p = _
  rw [PiLp.smul_apply,smul_eq_mul,column_p,rest_p,gamma]
  ring

theorem close_columns {v : MHD.PlaneEquations.Point} {y : Y 2}
    (c : CloseAt u d w v y N q) (hd : ContDiffAt ℝ ∞ d.sol (w.base v y))
    (hn : 6 ≤ N) (hq : 28 ≤ q) (he : 0 < ε) (hu : ε ≤ 1) (hj : 0 < w.J v) :
    let J := w.J v
    let z := w.base v y
    dist (jet ε J u.sol z) (jet ε J d.sol z) ≤ ε^28 + J * ε^27 ∧
    ∀ j k, |tensor ε J u.sol z j k - tensor ε J d.sol z j k| ≤ J^2 * ε^27 := by
  have hq' : ε^q/2 ≤ ε^28 := (half_le_self (pow_pos he q).le).trans
    (pow_le_pow_of_le_one he.le hu hq)
  refine ⟨jet_difference he hj (fun k => ?_) (fun j k => ?_),
    tensor_difference he (fun j k => ?_)⟩
  · have hv := (c.value hn).trans hq'
    rw [dist_eq_norm] at hv
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans hv
  · have hv := (c.spatial hn hd j).trans hq'
    rw [dist_eq_norm] at hv
    rw [grad,grad,Divergence.D_field (c.smooth.differentiableAt (by simp)),
      Divergence.D_field (hd.differentiableAt (by simp)),← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans hv
  · let α : Word 0 := fun _ => 0
    have hv := (c.small _ (by show 0+[j].length+[0].length+3 ≤ N; simp; omega)
      (CartesianEnergy.appendWord (CartesianEnergy.appendWord α [j]) [0])).trans hq'
    rw [← CartesianEnergy.step_spaceJet,← CartesianEnergy.step_spaceJet,
      CartesianEnergy.spaceJet_zero] at hv
    rw [mixed_sub (c.smooth.of_le (by decide)) (hd.of_le (by decide)),
      mixed_column (U := u.sol-d.sol) ((c.smooth.sub hd).of_le (by decide)),← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans hv

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
include h g

theorem plane_column (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) (y : Y 2) (j : Fin 3) (k : Slot) :
    w.J (s,b) * grad d.sol (w.base (s,b) y) j k =
      if j = 0 then w.N (s,b) k else 0 := by
  have ht := (g.incoming _ hs).2
  have hx := Reference.weighted_eq h.ready h.plane w (g.box hs hb) ht y
  have hd := (Reference.smooth_physical h.ready h.plane w (g.box hs hb) ht y).1
  rw [grad,Divergence.D_field (hd.differentiableAt (by simp))]
  cases j using Fin.cases with
  | zero => exact congrArg (fun z : PressureRows.SpatialJet => z.2.1 k) hx
  | succ j =>
    rw [if_neg (Fin.succ_ne_zero j)]
    exact congrArg (fun z : PressureRows.SpatialJet => z.2.2 j k) hx

theorem plane_pressure (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) (y : Y 2) (j : Fin 3) :
    w.J (s,b) * grad d.sol (w.base (s,b) y) j p =
      if j = 0 then ε * Pressure.slope i else 0 := by
  rw [plane_column h g hs hb y,w.N_pressure (g.box hs hb)]
  rfl

theorem plane_hessian (hs : s ∈ Times ε τ i) (hb : |b| < ρ) (y : Y 2) (j : Fin 3) :
    w.J (s,b) * |tensor ε (w.J (s,b)) d.sol (w.base (s,b) y) j p| ≤
      |Pressure.slope i| * |w.Jα (s,b)| := by
  have hy := g.box hs hb.le
  have ht := (g.incoming _ hs).2
  have hd := (Reference.smooth_physical h.ready h.plane w hy ht y).1
  have h₁ := pressure_hessian (ε := ε) (G := fun v => w.J (s,v))
    (hd.of_le (by decide)) (w.J_pos hy ht) (base_derivative hy w y) (w.J_label hy) j
  have h₂ : ∀ᶠ v in 𝓝 b, w.J (s,v) * grad d.sol (w.base (s,v) y) j p =
      w.J (s,b) * grad d.sol (w.base (s,b) y) j p := by
    filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const hb] with v hv
    change |v| < ρ at hv
    rw [plane_pressure h g hs hv.le y,plane_pressure h g hs hb.le y]
  rw [h₁ h₂,mul_comm |Pressure.slope i|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change |w.J (s,b) / ε * grad d.sol (w.base (s,b) y) j p| ≤ _
  rw [div_mul_eq_mul_div,plane_pressure h g hs hb.le y]
  split
  · rw [mul_div_cancel_left₀ _ h.time.pos.ne']
  rw [zero_div,abs_zero]
  exact abs_nonneg _

include hg in
theorem plane_near (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) (y : Y 2) :
    dist (jet ε (w.J (s,b)) d.sol (w.base (s,b) y)) (limitJet i) ≤ L*ε := by
  have hy := g.box hs hb
  have hx := hg.all _ hy
  apply near h.time.pos hg.cost
  · intro k
    rw [Window.base,(incoming_physical h.ready h.plane w hy (g.incoming _ hs).2 y).2,
      ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans hx.state
  intro j k
  rw [plane_column h g hs hb y]
  simp only [limitJet]
  split
  · rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ k).trans hx.column
  simpa only [mul_zero,sub_zero,abs_zero] using mul_nonneg hg.cost.le (sq_nonneg ε)

end MHDFourCusp.Terminal.ClockVariation
end
