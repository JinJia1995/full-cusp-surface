import MHDFourCusp.TiltedRestart27Pole

/-!
# Uniform drift and pressure characterization of the moving center

A minimizer of the spacing stays close to the pressure label at
contact. Its physical displacement is even smaller. This gives a
uniform physical cone for the center and identifies it using values
of the pressure derivative on the original physical solution.
-/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.Tube
open Set

def minDrift (c C : ℝ) : ℝ := upper c C/3*(C/c)+upper c C

theorem minDrift_pos {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : 0 < minDrift c C := by
  have hu := upper_pos hc hC
  unfold minDrift
  positivity

theorem Slice.minimum_distance {J X : ℝ → ℝ} {r c C h u m : ℝ}
    (g : Slice J r c C h u) (hm : Minimizes J r m)
    (der : ∀ a ∈ Labels r, HasDerivAt X (J a) a)
    (small : C/c*h ≤ 1) :
    |X m-X u| ≤ minDrift c C*h := by
  have hU := upper_pos g.lo g.hi
  have bound : |u-m|^2 ≤ C/c*h := by
    rw [abs_sub_comm,sq_abs]
    exact g.shift hm
  have dist : |u-m| ≤ 1 := le_of_sq_le_sq (by simpa using bound.trans small) zero_le_one
  have cube : |u-m|^3 ≤ C/c*h := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg _) dist).trans bound
  rw [abs_sub_comm]
  apply (g.displacement hm der g.reference).2.trans
  have price := mul_le_mul_of_nonneg_left cube (by positivity : 0 ≤ upper c C/3)
  have fee := mul_le_of_le_one_right (mul_nonneg hU.le g.time) dist
  exact (add_le_add price fee).trans_eq (by unfold minDrift; ring)

end MHDFourCusp.Tube

namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label D db)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)

theorem Budget.minimum_pressure (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ V > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {q₀ : Chart} {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z t, t ∈ Ico t₀ (t₀+T z) →
        let d := h.trial z
        let y := h.center z
        let X := normalPosition d.q d.F y (t-t₀)
        let J := normalSpacing d.q d.F y (t-t₀)
        let pressure := fun x => ((fixedEigen i).scaled ε).ℓ (D db u.sol (event t x z))
        ∃ m, Tube.Minimizes J r m ∧ |X m-label (Y z)| ≤ V*(t₀+T z-t) ∧
          ∀ x, |x-label (Y z)| < coreWidth i k w.Δ*ε^6 → pressure x ≤ pressure (X m) := by
  obtain ⟨L,hL,anchor⟩ := w.anchor_lipschitz i M
  let c₀ := tubeLow i k
  let C₀ := tubeHigh i w
  have drift := Tube.minDrift_pos (tubeLow_pos i hk) (tubeHigh_pos i w)
  have short : ∀ᶠ e : ℝ in 𝓝 0, C₀/c₀*(e*(2*e^50)) < 1 :=
    (show ContinuousAt (fun e : ℝ => C₀/c₀*(e*(2*e^50))) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  refine ⟨_,add_pos drift hL,?_⟩
  filter_upwards [anchor,w.core_root i hk M,w.normal_slices i hk,
    short.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT zero_lt_one]
    with ε speed root slices small he
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right src row init z t ht d y X J pressure
  let s := t-t₀
  have hs : s ∈ Ico 0 d.T := by
    refine ⟨sub_nonneg.mpr ht.1,?_⟩
    change t-t₀ < (h.trial z).T
    rw [h.trial_time]
    linarith only [ht.2]
  have dt : d.T-s = t₀+T z-t := by
    change (h.trial z).T-(t-t₀) = _
    rw [h.trial_time]
    ring
  have g := (slices d hr left right src (h.trial_last z) y (h.zero z)).1 s hs
  obtain ⟨m,hm⟩ := g.minimum
  have mem (v) (hv : v ∈ Tube.Labels r) : v ∈ Icc (a 0) (b 0) := by
    rw [left,right]
    exact hv
  refine ⟨m,hm,?_,?_⟩
  · have cost : C₀/c₀*(ε*(d.T-s)) ≤ 1 := by
      have hq : d.T-s ≤ 2*ε^50 :=
        (sub_le_self _ hs.1).trans ((h.trial_time z).trans_le (h.duration z).2)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq he.1.le)
        (div_nonneg (tubeHigh_pos i w).le (tubeLow_pos i hk).le)).trans small.le
    have der (v) (hv : v ∈ Tube.Labels r) : HasDerivAt X (J v) v :=
      d.normalPosition_deriv y hs (mem v hv)
    have jump := g.minimum_distance hm der cost
    have rate : |X (y.val 0)-label (Y z)| ≤ L*(d.T-s) := by
      dsimp only [X,normalPosition]
      rw [normalLabel_self]
      exact (speed h src row init z s hs).1
    rw [← dt,add_mul]
    exact (abs_sub_le _ (X (y.val 0)) _).trans (add_le_add
      (jump.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (sub_nonneg.mpr hs.2.le) he.2.le) drift.le)) rate)
  intro x near
  obtain ⟨v,hv,eq,_⟩ := root h hr left right src row init z s hs x near
  have compare (a') (ha' : a' ∈ Tube.Labels r) :
      pressure (X a') = (J a')⁻¹ ∧ 0 < J a' := by
    let y' : Icc a b := ⟨_,normalLabel_mem y (mem a' ha')⟩
    let P := d.F (atLabel s y')
    have sm : Smooth d.q P := (d.data s hs y').1
    have read := h.normal_read started z (mem a' ha') hs
    dsimp only at read
    rw [show t₀+s=t by unfold s; ring] at read
    have grad : D db u.sol (event t (X a') z) = D db d.q.u (d.q.graph P) := read.2.2 [some 0]
    refine ⟨?_,sm.valid.positive⟩
    dsimp only [pressure]
    rw [grad,← row,← d.row,(cartesian_gradient sm).2]
    rfl
  change X v = x at eq
  rw [← eq,(compare v hv).1,(compare m hm.1).1]
  simpa only [one_div] using one_div_le_one_div_of_le (compare m hm.1).2 (hm.2 v hv)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.minimum_pressure
