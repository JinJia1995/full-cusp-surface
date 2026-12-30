import MHDFourCusp.TiltedMovingLetters
import MHDFourCusp.TiltedMovingClosed
import MHDFourCusp.TiltedRestart27CoreModulus

/-!
# The pressure strip lies strictly inside a single physical column

Uniformity as the amplitude tends to zero uses the order-zero
bound on the actual spacing and the speed of the marked ray.
The high-order flattened chart cost need not be bounded in this
limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9300
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label)
open CartesianEnergy (perturbedProblem)
open Roof (attach)
open Collar (fixedEigen)
open scoped ContDiff

variable {ε t₀ κ t k r : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point} {z : Angles}

theorem CenteredPencil.incoming_read
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (start : 0 < t₀) (ht : t ∈ Ico t₀ (t₀+T z)) {v : ℝ} (hv : v ∈ Icc (a 0) (b 0)) :
    let y := (t-(t₀+T z),z,v)
    let x := h.longitudeAt z t v
    attach T h.position y = x ∧
    (attach T h.field y).2.1.1 = h.spacingAt z t v ∧
    (attach T h.field y).1 = u.sol (event t x z) := by
  intro y x
  have neg : y.1 < 0 := sub_neg.mpr ht.2
  have eq : Roof.place T y = (t-t₀,z,v) := by
    rw [Roof.place,Roof.inset_eq]
    change (T z+(t-(t₀+T z)),z,v) = _
    rw [show T z+(t-(t₀+T z))=t-t₀ by ring]
  simp only [attach,if_pos neg,eq]
  have hs : t-t₀ ∈ Ico 0 (h.trial z).T := ⟨sub_nonneg.mpr ht.1,by
    rw [h.trial_time z,sub_lt_iff_lt_add,add_comm]
    exact ht.2⟩
  have read := h.joint_read start z (h.normal_phase z hv).1 hs
  have active := h.physical_match start ht hv
  exact ⟨congrArg Prod.fst read,active.1.symm,active.2.symm⟩

theorem CenteredPencil.longitude_cost
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (ht : t ∈ Ico t₀ (t₀+T z))
    (pay : ∀ s ∈ Ico 0 (h.trial z).T, ∀ y : Icc a b,
      ‖state (h.trial z).q ((h.trial z).F (atLabel s y))‖ ≤ w.B₀+2)
    {v : ℝ} (hv : v ∈ Icc (a 0) (b 0)) :
    |h.longitudeAt z t v-h.longitudeAt z t (h.label z)| ≤ (w.B₀+2)*|v-h.label z| := by
  let d := h.trial z
  let y := h.center z
  have hs : t-t₀ ∈ Ico 0 (h.trial z).T := ⟨sub_nonneg.mpr ht.1,by
    rw [h.trial_time z,sub_lt_iff_lt_add,add_comm]
    exact ht.2⟩
  have der (x) (hx : x ∈ Icc (a 0) (b 0)) : HasDerivAt (h.longitudeAt z t) (h.spacingAt z t x) x :=
    d.normalPosition_deriv y hs hx
  have cost (x) (hx : x ∈ Icc (a 0) (b 0)) : ‖deriv (h.longitudeAt z t) x‖ ≤ w.B₀+2 := by
    let q : Icc a b := ⟨_,normalLabel_mem y hx⟩
    let Z := state d.q (d.F (atLabel (t-t₀) q))
    rw [(der x hx).deriv]
    exact (norm_fst_le Z.2.1).trans
      ((norm_fst_le Z.2).trans ((norm_snd_le Z).trans (pay _ hs q)))
  have fee := (convex_Icc (𝕜 := ℝ) (a 0) (b 0)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (der x hx).differentiableAt) cost (Ioo_subset_Icc_self (h.label_inside z)) hv
  simpa only [Real.norm_eq_abs] using fee

theorem Budget.strip_read (w : Budget) (i : Family) (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z t, t ∈ Ico t₀ (t₀+T z) → ∀ v ∈ Icc (-(ε^8)) (ε^8),
      let y := (t-(t₀+T z),z,v)
      let x := h.longitudeAt z t v
      |x-label (Y z)| ≤ coreWidth i k w.Δ*ε^6/256 ∧
      attach T h.position y = x ∧
      (attach T h.field y).2.1.1 = h.spacingAt z t v ∧
      (attach T h.field y).1 = u.sol (event t x z) := by
  obtain ⟨C,hC,motion⟩ := w.anchor_lipschitz i M
  have p := coreWidth_pos i hk w.hΔ
  have small : ∀ᶠ e in 𝓝 (0:ℝ),
      (w.B₀+2)*(2*e^2)+C*(2*e^44) < coreWidth i k w.Δ/256 :=
    (show ContinuousAt (fun x : ℝ => (w.B₀+2)*(2*x^2)+C*(2*x^44)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp; positivity)
  have width : ∀ᶠ e in 𝓝 (0:ℝ), e^6 < w.Δ :=
    (show ContinuousAt (fun x : ℝ => x^6) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using w.hΔ)
  filter_upwards [w.anchor_motion i M,w.packed_bound i,motion,Ioo_mem_nhdsGT zero_lt_one,
    small.filter_mono nhdsWithin_le_nhds,width.filter_mono nhdsWithin_le_nhds]
    with ε labelFee packed drift he fee narrow
  intro ξ u q₀ a b t₀ κ c A T Y h start src row init z t ht v hv y x
  let d := h.trial z
  have r : ε^8 ≤ w.Δ*ε^2 := (show ε^8 = ε^6*ε^2 by ring).trans_le
    (mul_le_mul_of_nonneg_right narrow.le (sq_nonneg _))
  have inside : v ∈ Icc (a 0) (b 0) :=
    ⟨d.left.trans ((neg_le_neg r).trans hv.1),hv.2.trans (r.trans d.right)⟩
  refine ⟨?_,h.incoming_read start ht inside⟩
  have ht' : t-t₀ ∈ Ico 0 d.T := ⟨sub_nonneg.mpr ht.1,by
    rw [show d.T = T z from h.trial_time z,sub_lt_iff_lt_add,add_comm]
    exact ht.2⟩
  have shift := (drift h src row init z (t-t₀) ht').1
  have close : |h.longitudeAt z t (h.label z)-label (Y z)| ≤ C*(2*ε^50) := by
    rw [CenteredPencil.longitudeAt,CenteredPencil.label,normalPosition,normalLabel_self]
    refine shift.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [h.trial_time z]
    linarith only [ht.1,(h.duration z).2]
  have price := h.longitude_cost ht (fun s hs y => packed d s hs y [] (by simp)) inside
  have center : |h.label z| ≤ ε^8 := (labelFee h src row init z).1.trans
    (pow_lt_pow_right_of_lt_one₀ he.1 he.2 (show 8 < 25 by decide)).le
  have near : |v-h.label z| ≤ 2*ε^8 :=
    (abs_sub _ _).trans (by linarith only [abs_le.mpr hv,center])
  have B := w.hB
  refine (abs_sub_le _ (h.longitudeAt z t (h.label z)) _).trans
    ((add_le_add (price.trans (mul_le_mul_of_nonneg_left near (by positivity))) close).trans ?_)
  linarith only [mul_lt_mul_of_pos_right fee (pow_pos he.1 6)]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.strip_read
