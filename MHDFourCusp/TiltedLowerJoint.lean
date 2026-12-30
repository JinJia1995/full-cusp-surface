import MHDFourCusp.TiltedLowerSources
import MHDFourCusp.TiltedLowerRegularCoefficient

/-! The unscaled lower Z source and the transverse cross are work
against a single normal image. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy
open Cusp
namespace Fields

theorem test_comm_normal (f : Fields) (p : Point) (z : State) :
    f.M p (f.test p z) = f.test p (f.M p z) := by
  simp only [test, H_apply, map_sub, map_smul, M]

theorem normal_source_test (f : Fields) (p : Point) (hu : f.U p ∈ Ω) (z q : State) :
    f.A p (f.test p z) (f.M p q) = f.A p (f.M p z) (f.test p q) := by
  have ha (v w : State) : f.A p (f.M p v) w = f.A p v (f.M p w) :=
    normal_adj hu v w
  have hh (v w : State) : f.A p (f.test p v) w = f.A p v (f.test p w) :=
    H_adj hu v w
  rw [← ha, test_comm_normal, hh]

theorem cross_normal_image (f : Fields) (Z : Point → State) (p : Point) :
    f.cross Z p = 2 * f.A p (f.M p (Z p))
      ((f.m p * f.J p) • ∑ i, f.D i p (partialD (.y i) Z p)) := by
  have e : Z p - f.test p (Z p) = f.m p • f.M p (Z p) := by
    simp only [test, H_apply, sub_sub_cancel, M]
  rw [cross, e]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem joint_lower_Z_work (f : Fields) (Z : Point → State) (p : Point)
    (hu : f.U p ∈ Ω) (q q₀ : State) (hJL : f.JL Z p = f.M p q + f.J p • q₀) :
    2 * f.A p (f.test p (Z p)) (f.JL Z p) + f.cross Z p =
      2 * f.A p (f.M p (Z p))
        (f.test p q + (f.m p * f.J p) • ∑ i, f.D i p (partialD (.y i) Z p)) +
      2 * f.J p * f.A p (f.test p (Z p)) q₀ := by
  rw [hJL, cross_normal_image]
  simp only [map_add, map_smul, smul_eq_mul, normal_source_test f p hu]
  ring

def lowerSideMatrix (f : Fields) (p : Point) (a : Fin 2 → ℝ) : Mat :=
  ∑ i, a i • f.D i p

def lowerClockMatrix (f : Fields) (p : Point) (a : Fin 2 → ℝ) : Mat :=
  ContinuousLinearMap.id ℝ State - f.lowerSideMatrix p a

theorem lowerClockMatrix_apply (f : Fields) (p : Point) (a : Fin 2 → ℝ) (z : State) :
    f.lowerClockMatrix p a z = z - ∑ i, a i • f.D i p z := by
  simp only [lowerClockMatrix, lowerSideMatrix, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]

/-- Coercivity uses the physical metric and the transverse speed at
the point, with no inverse spacing. -/
theorem lowerClockMatrix_coercive (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω)
    (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) (z : State) :
    (9/16 : ℝ) * f.A p z z ≤ f.A p (f.lowerClockMatrix p a z) z := by
  have hA : 0 ≤ f.A p z z := ConeSpeed.metric_nonneg hu z
  have hi (i : Fin 2) : a i * f.A p (f.D i p z) z ≤
      ((7/4 : ℝ) * f.A p z z) * |a i| := by
    have hb : |f.A p (f.D i p z) z| ≤ (7/4 : ℝ) * f.A p z z :=
      (ConeSpeed.symbol_bound i.succ hu z).trans
        (mul_le_mul_of_nonneg_right (hs i) hA)
    apply (le_abs_self _).trans
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum] at hsum
  have ht := mul_le_mul_of_nonneg_left ha (show 0 ≤ (7/4 : ℝ) * f.A p z z by positivity)
  rw [lowerClockMatrix_apply]
  simp only [map_sub, map_sum, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  linarith only [hsum,ht]

theorem lowerClockMatrix_upper (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω)
    (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) (z : State) :
    f.A p (f.lowerClockMatrix p a z) z ≤ (23/16 : ℝ) * f.A p z z := by
  have hA : 0 ≤ f.A p z z := ConeSpeed.metric_nonneg hu z
  have hi (i : Fin 2) : -(((7/4 : ℝ) * f.A p z z) * |a i|) ≤
      a i * f.A p (f.D i p z) z := by
    have hb : |f.A p (f.D i p z) z| ≤ (7/4 : ℝ) * f.A p z z :=
      (ConeSpeed.symbol_bound i.succ hu z).trans
        (mul_le_mul_of_nonneg_right (hs i) hA)
    have hc : |a i * f.A p (f.D i p z) z| ≤ ((7/4 : ℝ) * f.A p z z) * |a i| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    exact (abs_le.mp hc).1
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  have ht := mul_le_mul_of_nonneg_left ha (mul_nonneg (by norm_num : (0:ℝ) ≤ 7/4) hA)
  rw [lowerClockMatrix_apply]
  simp only [map_sub, map_sum, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  linarith only [hsum,ht]

theorem lowerClockMatrix_inverse (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω)
    (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) :
    ∃ L : Mat, (∀ z, L (f.lowerClockMatrix p a z) = z) ∧
      (∀ z, f.lowerClockMatrix p a (L z) = z) := by
  let K := f.lowerClockMatrix p a
  have hz (z : State) (hz : K z = 0) : z = 0 := by
    by_contra hn
    have hp : 0 < f.A p z z := metric_pos hu z hn
    have hc := f.lowerClockMatrix_coercive p a hu hs ha z
    change (9/16 : ℝ) * f.A p z z ≤ f.A p (K z) z at hc
    rw [hz, map_zero, ContinuousLinearMap.zero_apply] at hc
    linarith only [hc,hp]
  have hinj : Function.Injective K := fun x y hxy => sub_eq_zero.mp
    (hz (x-y) (by rw [map_sub,hxy,sub_self]))
  let e := (LinearEquiv.ofBijective K.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  exact ⟨e.symm.toContinuousLinearMap, e.symm_apply_apply, e.apply_symm_apply⟩

theorem lowerClockMatrix_isUnit (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω)
    (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) : IsUnit (f.lowerClockMatrix p a) := by
  obtain ⟨L,hL,hR⟩ := f.lowerClockMatrix_inverse p a hu hs ha
  let K := f.lowerClockMatrix p a
  have h₁ : K * L = 1 := ContinuousLinearMap.ext hR
  have h₂ : L * K = 1 := ContinuousLinearMap.ext hL
  exact ⟨⟨K,L,h₁,h₂⟩,rfl⟩

theorem lowerClockMatrix_ringInverse (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω)
    (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) (z : State) :
    Ring.inverse (f.lowerClockMatrix p a) (f.lowerClockMatrix p a z) = z ∧
      f.lowerClockMatrix p a (Ring.inverse (f.lowerClockMatrix p a) z) = z := by
  have h := f.lowerClockMatrix_isUnit p a hu hs ha
  exact ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ h) z,
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ h) z⟩

theorem lowerClockMatrix_adj (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (z w : State) :
    f.A p (f.lowerClockMatrix p a z) w = f.A p z (f.lowerClockMatrix p a w) := by
  simp only [lowerClockMatrix_apply, map_sub, map_sum, map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    D, transverse, A, symbol_adj _ hu]

/-- A uniform comparison with the old normal square, without using
Euclidean bounds that depend on the branch or the spacing. -/
theorem lowerClockInverse_damping (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω)
    (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) (L : Mat)
    (hL : ∀ z, f.lowerClockMatrix p a (L z) = z) (z : State) :
    (16/23 : ℝ) * f.A p z z ≤ f.A p z (L z) := by
  let K := f.lowerClockMatrix p a
  let r : ℝ := 16/23
  let w := L z - r • z
  have hpos : 0 ≤ f.A p (K w) w :=
    (mul_nonneg (by norm_num) (ConeSpeed.metric_nonneg hu w)).trans
      (f.lowerClockMatrix_coercive p a hu hs ha w)
  have hx : f.A p (K z) (L z) = f.A p z z :=
    (f.lowerClockMatrix_adj p a hu z (L z)).trans (congrArg (f.A p z) (hL z))
  have hval : f.A p (K (L z)) (L z) = f.A p z (L z) :=
    congrArg (fun u => f.A p u (L z)) (hL z)
  have hy : f.A p (K (L z)) z = f.A p z z :=
    congrArg (fun u => f.A p u z) (hL z)
  have hupper := mul_le_mul_of_nonneg_left (f.lowerClockMatrix_upper p a hu hs ha z)
    (sq_nonneg r)
  change 0 ≤ f.A p (K (L z - r • z)) (L z - r • z) at hpos
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hx, hy, hval] at hpos
  dsimp only [r] at hpos hupper
  linarith only [hpos, hupper]

/-- The operator in the additional longitudinal work is self-adjoint
for the physical metric: B K⁻¹ = K⁻¹ − I where K=I−B. -/
theorem lowerSide_inverse_adj (f : Fields) (p : Point) (a : Fin 2 → ℝ) (L : Mat)
    (hu : f.U p ∈ Ω) (hL : ∀ z, f.lowerClockMatrix p a (L z) = z) (z w : State) :
    f.A p (f.lowerSideMatrix p a (L z)) w = f.A p z (f.lowerSideMatrix p a (L w)) := by
  let K := f.lowerClockMatrix p a
  have hK (v w : State) : f.A p (K v) w = f.A p v (K w) :=
    f.lowerClockMatrix_adj p a hu v w
  have Lsym : f.A p (L z) w = f.A p z (L w) := by
    calc
      _ = f.A p (L z) (K (L w)) := by rw [show K (L w) = w from hL w]
      _ = f.A p (K (L z)) (L w) := (hK _ _).symm
      _ = _ := by rw [show K (L z) = z from hL z]
  have hB (z : State) : f.lowerSideMatrix p a (L z) = L z - z := by
    calc
      _ = L z - f.lowerClockMatrix p a (L z) := by
        rw [lowerClockMatrix, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, sub_sub_cancel]
      _ = L z - z := by rw [hL z]
  simp only [hB, map_sub, ContinuousLinearMap.sub_apply, Lsym]

/-- A transverse derivative in the old clock contains a time slot.
Use the same tilted Z equation to replace that slot before estimating.
Only the inverse of the time matrix is used, never the inverse of J. -/
theorem cross_vector_without_time (f : Fields) (Z : Point → State) (p : Point)
    (a : Fin 2 → ℝ) (side : Fin 2 → State) (L : Mat)
    (hs : ∀ i, partialD (.y i) Z p = side i - a i • partialD .t Z p)
    (hL : ∀ v : State, L (v - ∑ i, a i • f.D i p v) = v) :
    f.J p • (∑ i, f.D i p (partialD (.y i) Z p)) =
      f.J p • (∑ i, f.D i p (side i)) -
        (∑ i, a i • f.D i p (L (f.JL Z p - f.M p (partialD .a Z p) -
          f.J p • (f.σ p • partialD .a Z p + ∑ i, f.D i p (side i))))) := by
  let T := partialD .t Z p
  let d := partialD .a Z p
  let S := ∑ i, f.D i p (side i)
  have hsum : (∑ i, f.D i p (partialD (.y i) Z p)) =
      S - ∑ i, a i • f.D i p T := by
    simp only [hs,map_sub,map_smul,Finset.sum_sub_distrib,S,T]
  have htime : f.JL Z p - f.M p d - f.J p • (f.σ p • d + S) =
      f.J p • (T - ∑ i, a i • f.D i p T) := by
    unfold JL
    rw [hsum]
    change f.M p d + f.J p • (T + f.σ p • d + (S - ∑ i, a i • f.D i p T)) -
        f.M p d - f.J p • (f.σ p • d + S) = _
    simp only [smul_add,smul_sub]
    abel
  rw [hsum, htime, map_smul, hL, smul_sub]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, smul_comm]

end Fields
end MHDFourCusp.MHD.PressureEnergy

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureEnergy (Graph Col partialD Fields)
open PressureRows (D Axis dy db)
open Divergence (dt)

theorem lower_actual_remaining_joint (G : Graph) (W : Point → Col) (p : Point)
    (h : G.Smooth W p) (hu : G.fields.U p ∈ Ω)
    (hR : (G.q p).M (G.q p).R = 0)
    (hRi : ∀ i, (G.q p).M ((G.q p).RK i) = (G.q p).C i (G.q p).R) :
    let f := G.fields
    let Z := G.Z W
    let c := G.c p
    let e := lowerCurlRows c (Graph.diff W p)
    let q := c.Q e (W p) (G.change p)
    let q₀ := c.Q₀ e (W p) (G.change p)
    lowerRemaining G W p =
      2 * f.A p (f.M p (Z p))
        (f.test p q + (f.m p * f.J p) • ∑ i, f.D i p (partialD (.y i) Z p)) +
      2 * f.J p * f.A p (f.test p (Z p)) q₀ +
      TransportFlux.paired c (W p) (f.A p) (lowerActualYForce G W p) +
      G.errorY W p + G.lowerRegularCoefficient W p := by
  intro f Z c e q q₀
  have hJL : f.JL Z p = f.M p q + f.J p • q₀ := lower_actual_Z_source h hR hRi
  have hwork := f.joint_lower_Z_work Z p hu q q₀ hJL
  unfold lowerRemaining
  rw [show TransportFlux.material (G.c p) (G.curve W p) = lowerActualYForce G W p
    from funext (lower_actual_Y_source h)]
  change
    2 * f.A p (f.test p (Z p)) (f.JL Z p) +
      TransportFlux.paired c (W p) (f.A p) (lowerActualYForce G W p) +
      f.cross Z p + G.errorY W p + G.lowerRegularCoefficient W p = _
  rw [add_right_comm
    (2 * f.A p (f.test p (Z p)) (f.JL Z p))
    (TransportFlux.paired c (W p) (f.A p) (lowerActualYForce G W p))
    (f.cross Z p), hwork]

/-- The physical transverse derivatives of the same actual lower Z
column, after eliminating its tilted time slot. -/
theorem lower_actual_cross_without_time (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hg0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (h : G.Smooth W (affineClock t d₀ g x))
    (L : PressureEnergy.Mat) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let Z := G.Z W
    let a := fun i : Axis => t x * D (dy i) g x
    let side := fun i : Axis => D (dy i) (Z ∘ F) x
    (∀ v : State, L (v - ∑ i, a i • f.D i p v) = v) →
    f.J p • (∑ i, f.D i p (partialD (.y i) Z p)) =
      f.J p • (∑ i, f.D i p (side i)) -
        (∑ i, a i • f.D i p (L (f.JL Z p - f.M p (D db (Z ∘ F) x) -
          f.J p • (f.σ p • D db (Z ∘ F) x + ∑ i, f.D i p (side i))))) := by
  intro F p f Z a side hL
  have grad (i : Axis) := PressureRows.entrance_clock_native_gradient t dt db (dy i) d₀ g x
    Z (Z ∘ F) ht hb (hy i) hg hg0 hgb hn h.Z Filter.EventuallyEq.rfl
  have ht' : partialD .t Z p = (g x)⁻¹ • D dt (Z ∘ F) x :=
    (PressureEnergy.partial_eq h.Z .t).trans (grad 0).1
  have ha' : partialD .a Z p = D db (Z ∘ F) x :=
    (PressureEnergy.partial_eq h.Z .a).trans (grad 0).2.1
  have hs (i : Axis) : partialD (.y i) Z p = side i - a i • partialD .t Z p := by
    rw [ht', smul_smul, ← div_eq_mul_inv]
    change partialD (.y i) Z p =
      D (dy i) (Z ∘ F) x - (a i / g x) • D dt (Z ∘ F) x
    exact (PressureEnergy.partial_eq h.Z (.y i)).trans (grad i).2.2
  simpa only [ha'] using f.cross_vector_without_time Z p a side L hs hL

/-- Insert the exact time-slot elimination into the actual lower
remainder, without replacing the curl-corrected rows by zero. The
given speed and slope bounds supply the inverse. -/
theorem lower_actual_remaining_without_cross_time (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hg0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (h : G.Smooth W (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let Z := G.Z W
    let c := G.c p
    let e := lowerCurlRows c (Graph.diff W p)
    let q := c.Q e (W p) (G.change p)
    let q₀ := c.Q₀ e (W p) (G.change p)
    let a := fun i : Axis => t x * D (dy i) g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let Y := ∑ i : Axis, f.D i p (D (dy i) (Z ∘ F) x)
    let U := D db (Z ∘ F) x
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (G.q p).M (G.q p).R = 0 →
    (∀ i, (G.q p).M ((G.q p).RK i) = (G.q p).C i (G.q p).R) →
    lowerRemaining G W p =
      2 * f.A p (f.M p (Z p))
        (f.test p q + f.m p • (f.J p • Y - ∑ i, a i • f.D i p
          (L (f.M p q + f.J p • q₀ - f.M p U - f.J p • (f.σ p • U + Y))))) +
      2 * f.J p * f.A p (f.test p (Z p)) q₀ +
      TransportFlux.paired c (W p) (f.A p) (lowerActualYForce G W p) +
      G.errorY W p + G.lowerRegularCoefficient W p := by
  intro F p f Z c e q q₀ a L Y U hu hs ha hR hRi
  have hleft (z : State) : L (z - ∑ i, a i • f.D i p z) = z := by
    rw [← f.lowerClockMatrix_apply p a z]
    exact (f.lowerClockMatrix_ringInverse p a hu hs ha z).1
  have hcross := lower_actual_cross_without_time G W t d₀ g x ht hb hy hg hg0 hgb hn h L hleft
  have hJL : f.JL Z p = f.M p q + f.J p • q₀ := lower_actual_Z_source h hR hRi
  have hw := lower_actual_remaining_joint G W p h hu hR hRi
  change lowerRemaining G W p =
      2 * f.A p (f.M p (Z p))
        (f.test p q + (f.m p * f.J p) • ∑ i, f.D i p (partialD (.y i) Z p)) +
      2 * f.J p * f.A p (f.test p (Z p)) q₀ +
      TransportFlux.paired c (W p) (f.A p) (lowerActualYForce G W p) +
      G.errorY W p + G.lowerRegularCoefficient W p at hw
  rw [hw, mul_smul, hcross, hJL]

/-- Spend just one share of the signed normal square on the combined
normal-image work. This is a scalar estimate, not a bound on the
actual bracket. -/
theorem lower_joint_one_young {g d η a b n : ℝ}
    (hg : 0 ≤ g) (hd : 0 < d) (hη : 0 < η) :
    g * ((2*b+n)*a) ≤ η * (g*d*a^2) + g*(2*b+n)^2/(4*(η*d)) := by
  have hδ : 0 < η*d := mul_pos hη hd
  have hbase : (2*b+n)*a ≤ (η*d)*a^2 + (2*b+n)^2/(4*(η*d)) := by
    have h := sq_nonneg (2*(η*d)*a-(2*b+n))
    have hp : 0 < 4*(η*d) := by positivity
    apply (le_of_mul_le_mul_right ?_ hp)
    rw [add_mul ((η*d)*a^2) _ (4*(η*d)), div_mul_cancel₀ _ hp.ne']
    nlinarith only [h]
  have hg₁ := mul_le_mul_of_nonneg_left hbase hg
  calc
    _ ≤ g * ((η*d)*a^2 + (2*b+n)^2/(4*(η*d))) := hg₁
    _ = _ := by ring

/-- Once the tilted time slot is eliminated, its longitudinal principal
term is a flux derivative, not an additional differentiated load. -/
theorem lower_longitudinal_flux_rule
    {C : ℝ → Cusp.LocalEnergy.Form State} {M : ℝ → PressureEnergy.Mat}
    {Z : ℝ → State} {ell : ℝ → ℝ} {r : ℝ}
    {C' : Cusp.LocalEnergy.Form State} {M' : PressureEnergy.Mat} {Z' : State}
    {ell' : ℝ} (hC : HasDerivAt C C' r) (hM : HasDerivAt M M' r)
    (hZ : HasDerivAt Z Z' r) (hell : HasDerivAt ell ell' r)
    (hs : ∀ v w, C r v w = C r w v) :
    let V := M r (Z r)
    HasDerivAt (fun s => ell s * C s (M s (Z s)) (M s (Z s)))
      (2 * ell r * C r V (M r Z') + ell' * C r V V +
        ell r * (2 * C r V (M' (Z r)) + C' V V)) r := by
  intro V
  have hV := hM.clm_apply hZ
  have hq := Cusp.LocalEnergy.quadratic_rule hC hV hs
  have hh := hell.mul hq
  apply hh.congr_deriv
  dsimp only [V]
  simp only [map_add, ContinuousLinearMap.add_apply]
  ring

/-- The cutoff derivative in the corrected flux changes the normal
square from A(V,V) to A(V,K⁻¹V), which retains its sign. -/
theorem lower_flux_normal_square (f : Fields) (p : Point) (a : Axis → ℝ)
    (L : PressureEnergy.Mat) (hu : f.U p ∈ Ω)
    (hs : ∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hL : ∀ z, f.lowerClockMatrix p a (L z) = z) (V : State) :
    f.A p V V + f.A p V (f.lowerSideMatrix p a (L V)) = f.A p V (L V) ∧
      (16/23 : ℝ) * f.A p V V ≤ f.A p V (L V) := by
  have hB : f.lowerSideMatrix p a (L V) = L V - V := by
    calc
      _ = L V - f.lowerClockMatrix p a (L V) := by
        rw [Fields.lowerClockMatrix, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.id_apply, sub_sub_cancel]
      _ = L V - V := by rw [hL V]
  constructor
  · rw [hB,map_sub]
    ring
  · exact f.lowerClockInverse_damping p a hu hs ha L hL V

end MHDFourCusp.MHD.PressureWord.Top
end

