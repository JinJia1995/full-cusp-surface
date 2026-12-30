import MHDFourCusp.TiltedRestart27Development

/-!
# Spacelike regions for passage to a common physical limit

The flat interval in the plane roof is much wider than the time
increment. A cap of slope 9/16 returns to the original roof of
slope at most 1/2 before leaving that interval. The cap agrees with
the contact time in a full neighborhood of each incoming column.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary Regional RegularCost
open FullAtlas (Y transverse)
open Cauchy (Admissible Height top)
open PressureEnergy (Point)
open scoped ContDiff

def ridge (t₀ E X w x : ℝ) := t₀+2*E + 9/16*(w-|x-X|)

def cap (R : ℝ → ℝ) (τ : Y 2 → ℝ) (t₀ E X w : ℝ) : Height :=
  fun x y => max (R x) (min (τ y) (ridge t₀ E X w x))

variable {R : ℝ → ℝ} {τ : Y 2 → ℝ} {t₀ E X w : ℝ}

theorem ridge_slope (t₀ E X w : ℝ) (p q : Point) :
    ridge t₀ E X w (axis p)-ridge t₀ E X w (axis q) ≤ 9/16*dist p q := by
  have hx : |axis q-axis p| ≤ dist p q := by
    rw [← Real.dist_eq,dist_comm]
    exact dist_le_pi_dist p q (some 0)
  have h := abs_sub_le (axis q) (axis p) X
  unfold ridge
  linarith only [hx,h]

theorem cap_admissible (base : Admissible (fun x _ => R x))
    (per : ∀ j : Fin 2, Function.Periodic τ (Pi.single j (2*Real.pi) : Y 2)) (slope : ∀ y z, τ y-τ z ≤ 9/16*dist y z)
    (t₀ E X w : ℝ) : Admissible (cap R τ t₀ E X w) := by
  refine ⟨fun x y => (base.positive x y).trans_le (le_max_left _ _),?_,?_⟩
  · intro i p
    have yr : FullAtlas.transverse (Cauchy.shift i p) =
        FullAtlas.transverse p + (Pi.single i (2*Real.pi) : Y 2) := by
      rw [Cauchy.shift,transverse_shift]
      congr 1
      funext j
      by_cases h : j = i <;> simp [Pi.single_apply,h]
    have xr : Cartesian.longitudinal 2 (Cauchy.shift i p) = Cartesian.longitudinal 2 p :=
      congrArg Prod.snd (planeProj_shift i p)
    simp only [Cauchy.top,cap,xr,yr,per i _]
  intro p q
  let A := fun z : Point => ridge t₀ E X w (axis z)
  let S := fun z : Point => τ (FullAtlas.transverse z)
  let B := 9/16 * dist p q
  have ht : S p ≤ B + S q :=
    sub_le_iff_le_add.mp (lift_slope (by norm_num : (0:ℝ) ≤ 9/16) slope p q)
  have hx : A p ≤ B + A q := sub_le_iff_le_add.mp (ridge_slope t₀ E X w p q)
  have hm : min (S p) (A p) ≤ B + min (S q) (A q) := by
    rw [← min_add_add_left]
    exact min_le_min ht hx
  have hr : R (axis p) ≤ B + R (axis q) := sub_le_iff_le_add.mp (base.slope p q)
  apply sub_le_iff_le_add.mpr
  exact max_le (hr.trans (add_le_add le_rfl (le_max_left _ _)))
    (hm.trans (add_le_add le_rfl (le_max_right _ _)))

theorem cap_extension
    (base : PlaneFlow.Slope R) (plateau : ∀ x, |x-X| ≤ 16*w → R x = t₀+E/2)
    (he : 0 < E) (room : 4*E ≤ w) (upper : ∀ y, τ y ≤ t₀+2*E)
    {x t : ℝ} {y : Y 2} (old : R x ≤ t) (fresh : t < cap R τ t₀ E X w x y) :
    |x-X| < 16*w ∧ t₀ < t ∧ t < τ y ∧ t ≤ t₀+2*E := by
  have hw : 0 < w := by linarith
  have center := plateau X (by rw [sub_self,abs_zero]; positivity)
  have low := base X x
  rw [abs_sub_comm X x,center] at low
  have hi := (lt_max_iff.mp fresh).resolve_left (not_lt_of_ge old)
  obtain ⟨ht,ha⟩ := lt_min_iff.mp hi
  have near : |x-X| < 16*w := by
    unfold ridge at ha
    linarith only [ha,old,room,low,he]
  exact ⟨near,by linarith only [plateau x near.le,old,he],ht,ht.le.trans (upper y)⟩

theorem cap_center
    (plateau : ∀ x, |x-X| ≤ 16*w → R x = t₀+E/2)
    (hw : 0 < w) (lower : ∀ y, t₀+E/2 ≤ τ y) (upper : ∀ y, τ y ≤ t₀+2*E)
    {x : ℝ} (hx : |x-X| ≤ w) (y : Y 2) :
    cap R τ t₀ E X w x y = τ y := by
  have hi : τ y ≤ ridge t₀ E X w x :=
    (upper y).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)))
  rw [cap,min_eq_left hi,plateau x (by linarith),max_eq_right (lower y)]

theorem cap_width {W : ℝ} (hW : 0 < W) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε^50 ∧ 4*ε^50 ≤ W*ε^6/32 ∧
      16*(W*ε^6/32)+ε^24 < W*ε^6 := by
  have a : ∀ᶠ ε in 𝓝 (0:ℝ), 128*ε^44 < W :=
    (show ContinuousAt (fun x : ℝ => 128*x^44) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa)
  have b : ∀ᶠ ε in 𝓝 (0:ℝ), 2*ε^18 < W :=
    (show ContinuousAt (fun x : ℝ => 2*x^18) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa)
  filter_upwards [self_mem_nhdsWithin,a.filter_mono nhdsWithin_le_nhds,
    b.filter_mono nhdsWithin_le_nhds] with ε he ha hb
  change 0 < ε at he
  exact ⟨pow_pos he _,by linarith only [mul_lt_mul_of_pos_right ha (pow_pos he 6)],
    by linarith only [mul_lt_mul_of_pos_right hb (pow_pos he 6)]⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.cap_admissible
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.cap_extension
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.cap_center
