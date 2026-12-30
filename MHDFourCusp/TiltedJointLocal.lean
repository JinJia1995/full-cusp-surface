import MHDFourCusp.TiltedJointRecovery

/-!
# The local coefficient terms at the top

The loss in the physical tilt is ε⁻¹, whereas the bracket is O(ε²).
After multiplication the coefficient of the two tests is O(ε).
The constant is chosen before the order of differentiation.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open Recovery.Product
open PressureRows (Axis)
open PressureEnergy (Dir)
open SmallBracket (act scale pair)

variable (k : Cut)

def LZ (α : Word) (x : Point) :=
  let p := k.F x
  let b := Top.c k.q p
  b.JL (fun j => b.T (k.readout α x) ((base k.q).change p j))

def LB (α : Word) (x : Point) (i : Axis) :=
  -((k.readout α x).k i / k.q.J (k.F x)) • bracket k.q (k.F x)

def localWork (α : Word) (x : Point) :=
  let A₀ := Top.A k.q (k.F x)
  k.g x * (2*A₀ (k.Z α x) (k.LZ α x) + ∑ i, 2*A₀ (k.Y α x i) (k.LB α x i))

variable {k} {x : Point} {m ε M L c P A B K C : ℝ}

theorem AtPoint.radius_sq (h : k.AtPoint ε M L x) (α : Word) :
    k.q.J (k.F x) * (k.radius α x)^2 ≤ 2*L * k.highFlux α .t x := by
  let p := k.F x
  let W := clockMass k.q p (k.a x)
  let R := W (k.Z α x) + ∑ i, W (k.Y α x i)
  have hv : k.q.Valid p := h.valid.self_of_nhds
  obtain ⟨e,S,he,ht,hs⟩ := h.test
  have hl := zero_le_one.trans ht.metric
  have hw (z : State) : (1/2:ℝ) * Top.A k.q p z z ≤ W z := by
    have hm := clockMass_lower k.q p hv (k.a x) z h.speed
    rw [metricLength,Real.sq_sqrt (ConeSpeed.metric_nonneg hv.ambient z)] at hm
    exact (mul_le_mul_of_nonneg_right (by linarith only [h.slope] :
      (1/2:ℝ) ≤ 1-(7/4:ℝ)*∑ i, |k.a x i|) (ConeSpeed.metric_nonneg hv.ambient z)).trans hm
  have hw₀ (z : State) : 0 ≤ W z :=
    (mul_nonneg (by norm_num) (ConeSpeed.metric_nonneg hv.ambient z)).trans (hw z)
  have hR : 0 ≤ R := add_nonneg (hw₀ _) (Finset.sum_nonneg fun _ _ => hw₀ _)
  have test (z : State) (hz : W z ≤ R) : ‖z‖ ≤ Real.sqrt (2*L*R) := by
    apply Real.le_sqrt_of_sq_le
    have ht₀ : ‖z‖^2 ≤ L * Top.A k.q p z z := (ht.form _ hs z).reverse
    exact ht₀.trans ((mul_le_mul_of_nonneg_left
      (show Top.A k.q p z z ≤ 2*R by linarith only [hw z,hz]) hl).trans_eq (by ring))
  have hrad : k.radius α x ≤ Real.sqrt (2*L*R) := by
    rw [radius,Prod.norm_def,max_le_iff]
    refine ⟨test _ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hw₀ _)),?_⟩
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact test _ ((Finset.single_le_sum (f := fun j => W (k.Y α x j))
      (fun _ _ => hw₀ _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (hw₀ _)))
  have ht₁ : (k.radius α x)^2 ≤ 2*L*R := by
    simpa only [Real.sq_sqrt (show 0 ≤ 2*L*R by positivity)] using
      pow_le_pow_left₀ (show 0 ≤ k.radius α x from norm_nonneg _) hrad 2
  have hid : k.highFlux α .t x = k.q.J p * R :=
    affineColumnCurrent_time_signed k.q (k.W α) k.t k.d₀ k.g x
  rw [hid]
  exact (mul_le_mul_of_nonneg_left ht₁ hv.positive.le).trans_eq (mul_left_comm _ _ _)

def localFactor (P N : ℝ) := P*N + (N+P*N+2*(P*N))

theorem local_bounds (M P : ℝ) :
    ∃ N ≥ (1:ℝ), ∀ {k : Cut} {x : Point} {m ε L c A B K C : ℝ},
      k.Core x m ε M L c P A B K C → k.Germs x → ∀ α : Word,
      ‖k.LZ α x‖ ≤ localFactor P N * ε * k.radius α x ∧
      ∀ i, ‖k.LB α x i‖ ≤ P*N * ε * k.radius α x := by
  obtain ⟨N,hN,ht⟩ := SmallBracket.bounds P (recovery M P) (recovery_nonneg M P)
  refine ⟨N,hN,?_⟩
  intro k x m ε L c A B K C h hg α
  let d := h.transport
  have b := d.coeff
  have he := d.positive
  obtain ⟨hbr,ht₀⟩ := ht he d.small hg.smooth d.upper b
  obtain ⟨hw,hk⟩ := h.recover α
  have hh := ht₀ (k.readout α x) (k.radius α x) (norm_nonneg _) hw hk
  have hs := b.sigma.trans (mul_le_of_le_one_right (zero_le_one.trans b.one) d.small)
  have hj : |(Top.c k.q (k.F x)).J| ≤ 1 := by
    change |k.q.J (k.F x)| ≤ 1
    rw [abs_of_pos h.point.valid.self_of_nhds.positive]
    exact d.upper
  constructor
  · have hy (i : Axis) := act (b.D i) (hh (.y i))
    have ha := norm_add_le_of_le (hh .t) (scale hs (hh .a))
    refine (norm_add_le_of_le (act b.M (hh .a)) (scale hj (norm_add_le_of_le ha (pair hy)))).trans_eq ?_
    unfold localFactor
    ring
  · intro i
    have hr := h.ratio α i
    rw [← abs_neg] at hr
    refine (scale hr hbr).trans_eq ?_
    field_simp
    ring

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.AtPoint.radius_sq
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.local_bounds
