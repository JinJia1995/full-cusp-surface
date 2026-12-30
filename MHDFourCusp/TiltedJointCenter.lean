import MHDFourCusp.TiltedJointPackedClock

/-!
# First contact for the normalized centers

The spacing can equal one on the entrance. We therefore bootstrap the
*velocity*, not membership in an open spacing range. An additional
time barrier is improved by the clock on the very same trial prefix.
The normalized displacement then fits in the original closed entrance
balls; there is no enlargement of the compact region.
-/
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set Filter Topology

theorem center_by_improvement {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y] [CompactSpace Y]
    {F D : ℝ → Y → Frame.Q (Fin 2) X} {S ε V : ℝ}
    (hS : 0 ≤ S) (he : 0 < ε) (hV : 0 ≤ V) (hsmall : 2*ε^4 ≤ 1)
    (hsize : (V+1)*(3*ε^50) ≤ ε^4)
    (cont : ∀ s ∈ Icc 0 S, ∀ y, ContinuousAt (fun p : ℝ × Y => D p.1 p.2) (s,y))
    (der : ∀ s ∈ Icc 0 S, ∀ y, HasDerivAt (fun t => F t y) (D s y) s)
    (init : ∀ y, (F 0 y).2.1.1 ≤ 1 ∧ ‖D 0 y‖ ≤ V ∧ (D 0 y).2.1.1 + 2*ε^4 ≤ 0)
    (improve : ∀ t ∈ Icc 0 S, t ≤ 3*ε^50 →
      (∀ s ∈ Icc 0 t, ∀ y, dist (F s y) (F 0 y) ≤ ε^4 ∧ (F s y).2.1.1 ≤ 1) →
      t ≤ 2*ε^50 ∧ ∀ y, ‖D t y - D 0 y‖ ≤ ε^4) :
    S ≤ 3*ε^50 ∧ ∀ s ∈ Icc 0 S, ∀ y, dist (F s y) (F 0 y) ≤ ε^4 ∧ (F s y).2.1.1 ≤ 1 := by
  let c := fun s : ℝ => min (max s 0) S
  have hc : Continuous c := by unfold c; fun_prop
  have hcin (s) : c s ∈ Icc 0 S := ⟨le_min (le_max_right _ _) hS,min_le_right _ _⟩
  have ce {s} (hs : s ∈ Icc 0 S) : c s = s := by
    simp only [c,max_eq_left hs.1,min_eq_left hs.2]
  let d : C(ℝ × Y, Frame.Q (Fin 2) X) :=
    ⟨fun p => D (c p.1) p.2,continuous_iff_continuousAt.mpr fun p =>
      (cont _ (hcin p.1) p.2).comp (f := fun r : ℝ × Y => (c r.1,r.2))
        ((hc.comp continuous_fst).prodMk continuous_snd).continuousAt⟩
  have deq (s) (hs : s ∈ Icc 0 S) (y) : d.curry s y = D s y := by
    change D (c s) y = _
    rw [ce hs]
  have dnorm (s) (hs : s ∈ Icc 0 S) (y) :
      ‖(d.curry s - d.curry 0) y‖ = ‖D s y - D 0 y‖ := by
    change ‖d.curry s y - d.curry 0 y‖ = _
    rw [deq s hs,deq _ (left_mem_Icc.mpr hS)]
  let g := fun s => max (s-3*ε^50) (‖d.curry s - d.curry 0‖ - 2*ε^4)
  have hg : Continuous g :=
    (continuous_id.sub continuous_const).sup
      ((d.curry.continuous.sub continuous_const).norm.sub continuous_const)
  have ga : g 0 < 0 := by simp [g,he]
  have good (t) (ht : t ∈ Icc 0 S) (hbar : ∀ s ∈ Icc 0 t, g s ≤ 0) :
      ∀ s ∈ Icc 0 t, ∀ y, dist (F s y) (F 0 y) ≤ ε^4 ∧ (F s y).2.1.1 ≤ 1 := by
    have inc := Icc_subset_Icc_right (a := (0:ℝ)) ht.2
    have dr (r) (hr : r ∈ Icc 0 t) (y) : ‖D r y - D 0 y‖ ≤ 2*ε^4 := by
      rw [← dnorm r (inc hr)]
      exact ((d.curry r - d.curry 0).norm_coe_le_norm y).trans
        (sub_nonpos.mp (max_le_iff.mp (hbar r hr)).2)
    intro s hs y
    have sub := Icc_subset_Icc_right (a := (0:ℝ)) hs.2
    have hd (r) (hr : r ∈ Icc 0 s) := der r (inc (sub hr)) y
    constructor
    · have bound (r) (hr : r ∈ Icc 0 s) : ‖D r y‖ ≤ V+1 := by
        have h := (norm_sub_norm_le _ _).trans (dr r (sub hr) y)
        exact (sub_le_iff_le_add'.mp h).trans (add_le_add (init y).2.1 hsmall)
      have hh := (convex_Icc (𝕜 := ℝ) 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => F r y) (f' := fun r => D r y) (C := V+1)
        (fun r hr => (hd r hr).hasDerivWithinAt) bound
        (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
      rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at hh
      rw [dist_eq_norm]
      exact hh.trans ((mul_le_mul_of_nonneg_left (sub_nonpos.mp (max_le_iff.mp (hbar s hs)).1)
        (by positivity)).trans hsize)
    · let J := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) X)
      have hj (r) (hr : r ∈ Icc 0 s) :
          HasDerivAt (fun u => (F u y).2.1.1) (D r y).2.1.1 r :=
        J.hasFDerivAt.comp_hasDerivAt r (hd r hr)
      refine le_trans (Time.nonincrease (u := fun u => (F u y).2.1.1) hs.1
        (fun r hr => (hj r hr).continuousAt.continuousWithinAt) ?_) (init y).1
      intro r hr
      have hr' := Ico_subset_Icc_self hr
      let w := D r y - D 0 y
      have hn : |(D r y).2.1.1 - (D 0 y).2.1.1| ≤ 2*ε^4 := by
        rw [← Real.norm_eq_abs]
        exact (norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans
          ((norm_snd_le w).trans (dr r (sub hr') y)))
      exact ⟨_,(hj r hr').hasDerivWithinAt,by linarith only [(abs_le.mp hn).2,(init y).2.2]⟩
  have strict := Continuation.first_contact (b := S) hg.continuousOn ga (by
    intro t ht hbar
    have trial := sub_nonpos.mp (max_le_iff.mp (hbar t (right_mem_Icc.mpr ht.1))).1
    obtain ⟨hshort,hd⟩ := improve t ht trial (good t ht hbar)
    have small : ‖d.curry t - d.curry 0‖ ≤ ε^4 :=
      (ContinuousMap.norm_le _ (by positivity)).mpr fun y => (dnorm t ht y).trans_le (hd y)
    exact max_lt (sub_neg.mpr (by linarith only [hshort,pow_pos he 50]))
      (sub_neg.mpr (by linarith only [small,pow_pos he 4])))
  exact ⟨sub_nonpos.mp (max_le_iff.mp (strict S (right_mem_Icc.mpr hS)).le).1,
    good S (right_mem_Icc.mpr hS) fun s hs => (strict s hs).le⟩

theorem center_margin (i : Family) (K V : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 1 ∧ 2*ε^4 ≤ 1 ∧
      (V+1)*(3*ε^50) ≤ ε^4 ∧ K*ε^2 + 2*ε^4 ≤ ε*i.k := by
  have small : ∀ᶠ ε : ℝ in 𝓝 0,
      2*ε^4 < 1 ∧ (V+1)*3*ε^46 < 1 ∧ K*ε + 2*ε^3 < i.k :=
    ((show ContinuousAt (fun x : ℝ => 2*x^4) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)).and
      (((show ContinuousAt (fun x : ℝ => (V+1)*3*x^46) 0 by fun_prop).eventually_lt
        continuousAt_const (by norm_num)).and
        ((show ContinuousAt (fun x : ℝ => K*x + 2*x^3) 0 by fun_prop).eventually_lt
          continuousAt_const (by simpa using i.k_pos)))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds] with ε he h
  refine ⟨⟨he.1,he.2.le⟩,h.1.le,?_,?_⟩
  · calc
      _ = (V+1)*3*ε^46*ε^4 := by ring
      _ ≤ 1*ε^4 := mul_le_mul_of_nonneg_right h.2.1.le (by positivity)
      _ = _ := one_mul _
  · calc
      _ = ε*(K*ε + 2*ε^3) := by ring
      _ ≤ ε*i.k := mul_le_mul_of_nonneg_left h.2.2.le he.1.le

end MHDFourCusp.MHD.PressureWord.Top.Joint
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.center_by_improvement
