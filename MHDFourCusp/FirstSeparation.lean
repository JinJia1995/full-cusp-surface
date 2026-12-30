import MHDFourCusp.TiltedRestart27Roots

/-!
# Uniform spacing off the contact graph in the physical core

Inverting a ray at a physical point produces a label v. If the
spacing is small, both the time to that ray's own contact and the
distance to its terminal label are small. The speed of the latter
label and the upper bound on the same spacing then force the physical
point close to the same contact. This works up to the first time,
even at an angle attaining the minimum.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9700
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development Problem)
open FullCover (Angles)
open PressureRows (Chart label)
open Collar (fixedEigen)
open scoped ContDiff

private theorem reserve {D B C k ε : ℝ} (hD : 0 < D) (hB : 0 ≤ B) (hC : 0 < C)
    (hk : 0 < k) (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ {t a J : ℝ}, 0 ≤ t → k*(ε*t+a^2) ≤ J →
      D ≤ t+B*|a|+C*t → η ≤ J := by
  let R := D/(1+B+C)
  have pos : 0 < R := by unfold R; positivity
  have paid : (1+B+C)*R = D := mul_div_cancel₀ _ (by positivity)
  refine ⟨k*min (ε*R) (R^2),by positivity,?_⟩
  intro t a J ht hJ sep
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hk.le) hJ
  rcases le_or_gt R t with large|small
  · exact (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left large he.le).trans (le_add_of_nonneg_right (sq_nonneg _)))
  have off : R ≤ |a| := by
    by_contra miss
    have miss' := mul_le_mul_of_nonneg_left (lt_of_not_ge miss).le hB
    linarith only [sep,small,miss',mul_le_mul_of_nonneg_left small.le hC.le,paid]
  have sq := pow_le_pow_left₀ pos.le off 2
  rw [sq_abs] at sq
  exact (min_le_right _ _).trans (sq.trans (le_add_of_nonneg_left (mul_nonneg he.le ht)))

theorem Budget.physical_separation (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ D > (0:ℝ), ∃ η > (0:ℝ), ∀ {P : Problem 2 State}
      {u : Development P} {q₀ : Chart} {a b : Strip.Point 2} {t₀ κ r c A : ℝ}
      {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < r → a 0 = -r → b 0 = r → Source u q₀ t₀ ε c k A a b →
      q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z, let d := h.trial z
      let y := h.center z
      ∀ s ∈ Ico 0 d.T, ∀ v ∈ Tube.Labels r,
        D ≤ d.T-s+|normalPosition d.q d.F y s v-label (Y z)| →
        η ≤ normalSpacing d.q d.F y s v := by
  obtain ⟨C,hC,anchor⟩ := w.anchor_lipschitz i M
  filter_upwards [anchor,w.jet_bound i,w.normal_slices i hk,self_mem_nhdsWithin]
    with ε speed jets slices he D hD
  change 0 < ε at he
  obtain ⟨η,hη,sep⟩ := reserve hD (add_nonneg w.hB (by norm_num : (0:ℝ) ≤ 2)) hC
    (tubeLow_pos i hk) he
  refine ⟨η,hη,?_⟩
  intro P u q₀ a b t₀ κ r c A T Y h hr left right src row init z d y s hs v hv off
  let X := normalPosition d.q d.F y s
  have der (j) (hj : j ∈ Icc (a 0) (b 0)) :
      HasDerivAt X (normalSpacing d.q d.F y s j) j := d.normalPosition_deriv y hs hj
  have upper (j) (hj : j ∈ Icc (a 0) (b 0)) : ‖deriv X j‖ ≤ w.B₀+2 := by
    rw [(der j hj).deriv]
    exact jets d s hs ⟨_,normalLabel_mem y hj⟩ [] (by decide)
  have m : y.val 0 ∈ Icc (a 0) (b 0) := ⟨y.property.1 0,y.property.2 0⟩
  have n : v ∈ Icc (a 0) (b 0) := by rw [left,right]; exact hv
  have move := (convex_Icc (𝕜 := ℝ) (a 0) (b 0)).norm_image_sub_le_of_norm_deriv_le
    (fun j hj => (der j hj).differentiableAt) upper m n
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at move
  have path : |X (y.val 0)-label (Y z)| ≤ C*(d.T-s) := by
    rw [show X (y.val 0) = d.q.Φ (d.F (atLabel s y)) by simp only [X,normalPosition,normalLabel_self]]
    exact (speed h src row init z s hs).1
  have sl := (slices d hr left right src (h.trial_last z) y (h.zero z)).1 s hs
  apply sep (sub_nonneg.mpr hs.2.le) (sl.bounds v hv).1
  have e := (abs_sub_le (X v) (X (y.val 0)) (label (Y z))).trans (add_le_add move path)
  rw [add_assoc (d.T-s)]
  exact off.trans (add_le_add_left e _)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.physical_separation
