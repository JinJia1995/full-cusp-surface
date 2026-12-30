import MHDFourCusp.EntranceCoefficient

/-!
# Physical intervals and minimizing pressure labels

For fixed time and transverse point we restrict to a compact
subinterval. A minimizer of J exists there. We do not require
uniqueness or differentiability of a choice of minimizer.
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


def spacingLine (f : PressureRows.Chart) (s : ℝ) (y : Y 2) (a : ℝ) := f.J (event s a y)
def locationLine (f : PressureRows.Chart) (s : ℝ) (y : Y 2) (a : ℝ) := f.Φ (event s a y)

theorem event_graph (f : PressureRows.Chart) (s l : ℝ) (y : Y 2) :
    f.graph (event s l y) = event s (locationLine f s y l) y := by
  simpa only [locationLine,time_event,transverse_event] using (graph_coordinates f (event s l y)).symm

theorem event_label (s l : ℝ) (y : Y 2) : HasDerivAt (fun a => event s a y) db l := by
  have hx := (((hasDerivAt_id' l).smul_const (db : Space 2)).const_add
    (s • e (n := 2) none)).add_const (liftY y)
  rw [one_smul] at hx
  exact hx

theorem inner_label (hr : 0 < ρ) (hl : l ∈ Tube.Labels (ρ/4)) : |l| < ρ/2 :=
  (abs_le.mpr hl).trans_lt (by linarith only [hr])

namespace EntranceStrip
variable (g : EntranceStrip N q ρ u d w t)
include g

theorem line (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    let f := actualChart u w ρ t
    ∀ a ∈ Tube.Labels (ρ/4), HasDerivAt (locationLine f s y) (spacingLine f s y a) a ∧
      ContinuousAt (spacingLine f s y) a := by
  intro f a ha
  have hd := (g.at_level hs (inner_label g.size.1 ha) y).2.2.1
  have he := event_label s a y
  exact ⟨(hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a he,
    ((hd.fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := db))).continuousAt.comp (f := fun z => event s z y) he.continuousAt⟩

theorem slice (hg : PlaneGap ε 1 R ρ L U τ a x i w) (h : Threshold ε ρ ζ)
    (hq : 28 ≤ q) (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    Tube.Slice (spacingLine (actualChart u w ρ t) s y) (ρ/4)
      (lower i) (upper i) (ε*(τ i-s)) 0 := by
  have hr := g.size.1
  have ht := mul_pos h.positive (sub_pos.mpr (g.incoming _ (interior_subset hs)).2)
  refine ⟨by positivity,lower_pos i,upper_pos i,ht.le,by rw [abs_zero]; positivity,
    fun a ha => (g.line hs y a ha).2.continuousWithinAt,fun a ha => ?_⟩
  rw [sub_zero]
  exact g.shape hg h hq hs (inner_label hr ha) y

theorem graph_mem (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    let f := actualChart u w ρ t
    f.graph (event s l y) ∈ u.dom ∧ Divergence.divB u.sol (f.graph (event s l y)) = 0 := by
  have ht := interior_subset hs
  have ho := g.old ht hl.le y
  have h := g.points _ ht _ ho.1.le y
  obtain ⟨hv,he,_⟩ := g.at_level hs hl y
  dsimp only
  have hh : (actualChart u w ρ t).graph (event s l y) =
      w.base (s,oldLabel u w ρ s l y) y := by rw [← he]; exact hv.center
  rw [hh]
  exact ⟨h.inside,h.magnetic⟩

end EntranceStrip
namespace Leading

def bound (i : Family) (L ρ : ℝ) := 2*(L + price i ρ + ‖vector i‖)

theorem bound_pos (i : Family) (hL : 0 < L) (ρ : ℝ) : 0 < bound i L ρ := by
  have hp : 0 < price i ρ := zero_lt_one.trans_le (price_one i ρ)
  unfold bound
  positivity

end Leading

namespace FourEntrances
open Leading
variable (h : FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
include h g hg

theorem bounded (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    let f := actualChart u w ρ t
    let V := fderiv ℝ u.sol (f.graph (event s l y)) db
    |Pressure.slope i| ≤ f.J (event s l y)*(‖V‖/ε) ∧
    f.J (event s l y)*(‖V‖/ε) ≤ Leading.bound i L ρ := by
  let f := actualChart u w ρ t
  let V := fderiv ℝ u.sol (f.graph (event s l y)) db
  have he := h.time.pos
  have ht := interior_subset hs
  have ho := g.old ht hl.le y
  let b := oldLabel u w ρ s l y
  have hj : 0 < w.J (s,b) := (hg.price_bound h.time ht ho.1.le).1
  obtain ⟨hv,hx,_,hlo,hhi⟩ := g.at_level hs hl y
  have hf : 0 < f.J (event s l y) := (half_pos hj).trans hlo
  have h₀ : f.graph (event s l y) = w.base (s,b) y := by
    rw [← hx]; exact hv.center
  have ha : w.J (s,b)*‖V‖ ≤ (L+price i ρ+‖vector i‖)*ε := by
    have hn : ‖w.J (s,b) • V - ε • vector i‖ ≤ (L+price i ρ)*ε^2 := by
      unfold V
      rw [h₀]
      exact h.numerator g hg ht ho.1.le y
    have hb := norm_sub_norm_le (w.J (s,b) • V) (ε • vector i)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hj,abs_of_pos he] at hb
    have hp : 0 < price i ρ := zero_lt_one.trans_le (price_one i ρ)
    linarith only [hn,hb,mul_le_mul_of_nonneg_left
      (pow_le_of_le_one he.le h.time.small (by decide : (2:ℕ) ≠ 0)) (add_pos hg.cost hp).le]
  have hsigned : f.J (event s l y) * V MHD.p = ε * Pressure.slope i := g.signed hs hl y
  have h₁ := congrArg abs hsigned
  rw [abs_mul,abs_of_pos hf,abs_mul,abs_of_pos he] at h₁
  have h₂ := PiLp.norm_apply_le V MHD.p
  rw [Real.norm_eq_abs] at h₂
  change |Pressure.slope i| ≤ f.J (event s l y)*(‖V‖/ε) ∧
      f.J (event s l y)*(‖V‖/ε) ≤ Leading.bound i L ρ
  rw [← mul_div_assoc,le_div_iff₀ he,div_le_iff₀ he,Leading.bound]
  constructor
  · rw [mul_comm _ ε,← h₁]
    exact mul_le_mul_of_nonneg_left h₂ hf.le
  · exact (mul_le_mul_of_nonneg_right hhi.le (norm_nonneg _)).trans (by linarith only [ha])

end FourEntrances
end MHDFourCusp.Terminal
end
