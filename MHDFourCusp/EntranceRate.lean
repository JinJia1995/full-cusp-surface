import MHDFourCusp.EntranceResult

/-!
# Time variation of the actual minimum on each factor-two interval

The time furnished by the mean value theorem can depend on the
transverse point. A bound at all times would require further estimates.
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


def minimumCurve (f : PressureRows.Chart) (ρ : ℝ) (y : Y 2) (s : ℝ) :=
  compression f ρ (event s 0 y)

namespace StrongCompression
variable {A B H : ℝ} {f : PressureRows.Chart}
  (c : StrongCompression i τ ρ L A B u f)
include c

theorem value (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    |minimumCurve f ρ y s - ε*i.k*(τ i-s)| ≤ Leading.shift i L ρ * ε^2*(τ i-s) := by
  rw [minimumCurve,compression,Function.comp_apply,center_event]
  exact (c.maximum s hs y).2.2.2.2.2.2.2.1

theorem differentiable (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    DifferentiableAt ℝ (minimumCurve f ρ y) s := by
  have hv : DifferentiableAt ℝ (fun a => event a 0 y) s :=
    ((differentiableAt_id.smul_const (e (n := 2) none)).add_const
      ((0:ℝ) • e (some 0))).add_const (liftY y)
  exact ((c.smooth s hs y).2.1.differentiableAt (by simp)).comp s hv

theorem rate (he : 0 < ε) (hh : ε^50 ≤ H) (hu : H < 1/8) (y : Y 2) :
    ∃ s ∈ Ioo (τ i-2*H) (τ i-H), s ∈ interior (Times ε τ i) ∧
      |deriv (minimumCurve f ρ y) s + ε*i.k| ≤ 3*Leading.shift i L ρ * ε^2 := by
  have hp := (pow_pos he 50).trans_le hh
  have hi : τ i-2*H < τ i-H := by linarith only [hp]
  have sub : Icc (τ i-2*H) (τ i-H) ⊆ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    apply Icc_subset_Ioo <;> linarith only [hp,hh,hu,pow_pos he 50]
  have hd := fun z hz => c.differentiable (sub (a := z) hz) y
  obtain ⟨s,hs,hx⟩ := exists_deriv_eq_slope (minimumCurve f ρ y) hi
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
  refine ⟨s,hs,sub (Ioo_subset_Icc_self hs),?_⟩
  have h₁ := abs_le.mp (c.value (sub (left_mem_Icc.mpr hi.le)) y)
  have h₂ := abs_le.mp (c.value (sub (right_mem_Icc.mpr hi.le)) y)
  have heq := (eq_div_iff (sub_pos.mpr hi).ne').mp hx
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_right _ hp <;>
    linarith only [heq,h₁.1,h₁.2,h₂.1,h₂.2]

theorem envelope (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    let z := event s 0 y
    deriv (minimumCurve f ρ y) s =
      PressureRows.D Divergence.dt f.J (event s (ridge f ρ z) y) := by
  let m := fun a => ridge f ρ (event a 0 y)
  have ht : HasDerivAt (fun a => event a 0 y) Divergence.dt s := by
    have hx := (((hasDerivAt_id' s).smul_const (e (n := 2) none)).add_const
      ((0:ℝ) • e (some 0))).add_const (liftY y)
    rw [one_smul] at hx
    exact hx
  have hm : DifferentiableAt ℝ m s :=
    ((c.smooth s hs y).1.differentiableAt (by simp)).comp (f := fun a => event a 0 y) s ht.differentiableAt
  have hv : HasDerivAt (fun a => event a (m a) y)
      (Divergence.dt + deriv m s • db) s := by
    have hx := (((hasDerivAt_id' s).smul_const (e (n := 2) none)).add
      (hm.hasDerivAt.smul_const db)).add_const (liftY y)
    rw [one_smul] at hx
    exact hx
  have hc := c.maximum s hs y
  have hl : |m s| < ρ/2 := by
    have hi : |m s| < ρ/4 := hc.2.2.1
    linarith only [hi,abs_nonneg (m s)]
  have hΦ := (c.labels s hs y (m s) hl).2.2.1
  have hd := ((Reading.smooth_D hΦ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hv
  have hx : minimumCurve f ρ y = (f.J ∘ fun a => event a (m a) y) := by
    funext a
    rw [minimumCurve,compression,Function.comp_apply,center_event]
    rfl
  have hz : fderiv ℝ f.J (event s (m s) y) db = 0 := hc.2.2.2.1
  change deriv (minimumCurve f ρ y) s = _
  rw [hx,PressureRows.Chart.J,hd.deriv,map_add,map_smul]
  change fderiv ℝ f.J (event s (m s) y) Divergence.dt +
    deriv m s • fderiv ℝ f.J (event s (m s) y) db = _
  rw [hz,smul_zero,add_zero]
  rfl

theorem compressing (he : 0 < ε) (hε : 3*Leading.shift i L ρ * ε < i.k/2)
    (hh : ε^50 ≤ H) (hu : H < 1/8) (y : Y 2) :
    ∃ s ∈ Ioo (τ i-2*H) (τ i-H), s ∈ interior (Times ε τ i) ∧
      let e := event s (ridge f ρ (event s 0 y)) y
      Reading.first f e = 0 ∧
      |PressureRows.D Divergence.dt f.J e + ε*i.k| ≤ 3*Leading.shift i L ρ * ε^2 ∧
      PressureRows.D Divergence.dt f.J e < -ε*i.k/2 := by
  obtain ⟨s,hs,ht,hv⟩ := c.rate he hh hu y
  rw [c.envelope ht y] at hv
  refine ⟨s,hs,ht,(c.maximum s ht y).2.2.2.1,hv,?_⟩
  linarith only [(abs_le.mp hv).2,mul_lt_mul_of_pos_right hε he]

end StrongCompression
end MHDFourCusp.Terminal
end
