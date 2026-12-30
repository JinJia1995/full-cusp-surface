import MHDFourCusp.Pressure
import MHDFourCusp.Genuine

/-!
# The physical coefficient on the terminal characteristic

Use the spacing equation for the denominator and the state equation
for the numerator. Both have limits in the incoming chart. The
nonzero terminal amplitude cancels in the quotient, so the answer is
independent of the parametrization of the incoming ray.
-/
set_option autoImplicit false
namespace MHDFourCusp.MHD.PlaneRate
open Interaction PlaneEquations
open Filter Set
open scoped Topology
noncomputable section

/-- A spacing need only be defined on the open side of the terminal
time. Its value as a total function at T plays no role. -/
theorem ratio {J : ℝ → ℝ} {T d : ℝ}
    (hj : Tendsto J (𝓝[<] T) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[<] T, DifferentiableAt ℝ J t)
    (hl : Tendsto (deriv J) (𝓝[<] T) (𝓝 d)) :
    Tendsto (fun t => J t / (T-t)) (𝓝[<] T) (𝓝 (-d)) := by
  let f : ℝ → ℝ := fun t => if t < T then J t else 0
  have ef (t : ℝ) (ht : t < T) : f =ᶠ[𝓝 t] J :=
    eventually_of_mem (gt_mem_nhds ht) fun s hs => if_pos hs
  let S := {t | t < T ∧ DifferentiableAt ℝ J t}
  have hs : S ∈ 𝓝[<] T := inter_mem self_mem_nhdsWithin hd
  have diff : DifferentiableOn ℝ f S := fun t ht =>
    ((show DifferentiableAt ℝ J t from ht.2).congr_of_eventuallyEq (ef t ht.1)).differentiableWithinAt
  have hT : f T = 0 := if_neg (lt_irrefl _)
  have hc : ContinuousWithinAt f S T := by
    rw [ContinuousWithinAt,hT]
    apply (hj.mono_left (nhdsWithin_mono _ (show S ⊆ Iio T from fun _ h => h.1))).congr'
    exact eventually_of_mem self_mem_nhdsWithin fun t ht => (ef t ht.1).self_of_nhds.symm
  have ht : Tendsto (deriv f) (𝓝[<] T) (𝓝 d) := by
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t h
    exact (ef t h).deriv_eq.symm
  have dh := hasDerivWithinAt_Iic_of_tendsto_deriv diff hc hs ht
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Iic T \ {T} = Iio T by ext x; simp [lt_iff_le_and_ne]] at dh
  apply dh.neg.congr'
  filter_upwards [self_mem_nhdsWithin] with t h
  rw [slope_def_field,hT,(ef t h).self_of_nhds,sub_zero,← div_neg,neg_sub]

/-- Input from the incoming regular solution and the terminal traces.
Only the principal amplitude has to stay nonzero. The other amplitudes
may converge to arbitrary finite values. -/
structure Incoming (i : Family) (U : Field) (X : Scalar) (b a T : ℝ)
    (z : State) (v : ℝ) (w : Family → ℝ) : Prop where
  dom : z ∈ oblique
  live : ∀ᶠ t in 𝓝[<] T, CharacteristicAt i U X (t,a) ∧
    SolutionAt b U (graph X (t,a)) ∧ 0 < spacing X (t,a)
  value : Tendsto (fun t => pulled U X (t,a)) (𝓝[<] T) (𝓝 z)
  vanishes : Tendsto (fun t => spacing X (t,a)) (𝓝[<] T) (𝓝 0)
  main : Tendsto (fun t => amplitude i U X (t,a)) (𝓝[<] T) (𝓝 v)
  weak_limit : ∀ j, Tendsto (fun t => weak i U X j (t,a)) (𝓝[<] T) (𝓝 (w j))
  nonzero : v ≠ 0

namespace Incoming
variable {i : Family} {U : Field} {X : Scalar} {b a T : ℝ} {z : State} {v : ℝ}
  {w : Family → ℝ} (h : Incoming i U X b a T z v w)
include h

theorem spacing_rate :
    Tendsto (fun t => spacing X (t,a) / (T-t)) (𝓝[<] T) (𝓝 (-(genuine i z * v))) := by
  have hd : ∀ᶠ t in 𝓝[<] T, HasDerivAt (fun s => spacing X (s,a))
      (fderiv ℝ (spacing X) (t,a) (1,0)) t := by
    filter_upwards [h.live] with t ht
    have hf : DifferentiableAt ℝ (spacing X) (t,a) :=
      ((ht.1.smooth.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt
        (by decide)
    exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t a))
  refine ratio h.vanishes (hd.mono fun _ ht => ht.differentiableAt) ?_
  have hsum := tendsto_finset_sum Finset.univ fun j _ =>
    (((speedDerivative_smooth i j h.dom).continuousAt.tendsto.comp h.value).mul (h.weak_limit j))
  have hg := (speedDerivative_smooth i i h.dom).continuousAt.tendsto.comp h.value
  have hr := (hg.mul h.main).add (h.vanishes.mul hsum)
  simp only [zero_mul,add_zero,speedDerivative_self] at hr
  apply hr.congr'
  filter_upwards [hd,h.live] with t ht ht'
  rw [ht.deriv]
  exact (ht'.1.spacing_eq ht'.2.1).symm

theorem compresses : genuine i z * v < 0 := by
  have hs : 0 ≤ -(genuine i z * v) := by
    apply ge_of_tendsto h.spacing_rate
    filter_upwards [h.live,self_mem_nhdsWithin] with t ht hlt
    exact (div_pos ht.2.2 (sub_pos.mpr hlt)).le
  exact lt_of_le_of_ne (neg_nonneg.mp hs) (mul_ne_zero (genuine_ne i h.dom) h.nonzero)

theorem numerator :
    Tendsto (fun t => spacing X (t,a) • fderiv ℝ U (graph X (t,a)) (0,1)) (𝓝[<] T)
      (𝓝 (v • column i z)) := by
  have col (j : Family) := (column_smooth j h.dom).continuousAt.tendsto.comp h.value
  have total := tendsto_finset_sum Finset.univ fun j _ => (h.weak_limit j).smul (col j)
  have hk := (h.main.smul (col i)).add (h.vanishes.smul total)
  simp only [zero_smul,add_zero] at hk
  apply hk.congr'
  filter_upwards [h.live] with t ht
  exact (ht.1.state ht.2.1).2.symm.trans (graph_derivatives ht.1.diff ht.2.1.diff).2

/-- The exact vector limit along the incoming plane characteristic. -/
theorem coefficient :
    Tendsto (fun t => (T-t) • fderiv ℝ U (graph X (t,a)) (0,1)) (𝓝[<] T)
      (𝓝 ((-(genuine i z)⁻¹) • column i z)) := by
  have hlim := (h.spacing_rate.inv₀ (neg_ne_zero.mpr h.compresses.ne)).smul h.numerator
  have hcancel : (-(genuine i z * v))⁻¹ * v = -(genuine i z)⁻¹ := by
    rw [inv_neg, mul_inv, neg_mul, mul_assoc, inv_mul_cancel₀ h.nonzero, mul_one]
  rw [smul_smul, hcancel] at hlim
  apply hlim.congr'
  filter_upwards [h.live] with t ht
  rw [smul_smul, inv_div,div_mul_cancel₀ _ ht.2.2.ne']

theorem coefficient_ne : (-(genuine i z)⁻¹) • column i z ≠ 0 := by
  have hc : column i z ≠ 0 := by
    intro hz
    have hp := congrArg (coord p) hz
    rw [map_zero,coord_apply,column_p] at hp
    exact (mul_pos gamma_pos (show 0 < z p from h.dom.1)).ne' hp
  exact smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (genuine_ne i h.dom))) hc

end Incoming
end
end MHDFourCusp.MHD.PlaneRate
