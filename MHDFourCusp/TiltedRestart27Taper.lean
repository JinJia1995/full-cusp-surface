import MHDFourCusp.TiltedRestart27Flux
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Exact solenoidal localization on the cylinder

The cutoff error is the slope of the longitudinal cutoff times the
longitudinal magnetic component. A transverse primitive cancels this
error exactly. Since the correction has zero longitudinal magnetic
component, differentiating its scalar multiplier creates no error.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Solenoidal
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open Chain (directional mixed mixed_slots slots)
open GraphStep (Periods)
open Divergence (datumDiv)
open scoped ContDiff

variable {R : ℝ} {ξ : Space → State} {N : ℕ}

def gate : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩

def zoom (R : ℝ) : Space →L[ℝ] ℝ := R⁻¹ • ContinuousLinearMap.proj 0

def taper (R : ℝ) := (⇑gate : ℝ → ℝ) ∘ zoom R

def edge (R : ℝ) := Chain.directional spatialAxis 0 (taper R)

def trim (R : ℝ) (ξ : Space → State) := fun z =>
  taper R z • ξ z - edge R z • repair ξ z

theorem taper_smooth (R : ℝ) : ContDiff ℝ ∞ (taper R) :=
  gate.contDiff.comp (zoom R).contDiff

theorem edge_smooth (R : ℝ) : ContDiff ℝ ∞ (edge R) :=
  (contDiff_infty_iff_fderiv.mp (taper_smooth R)).2.clm_apply contDiff_const

theorem taper_shift (R : ℝ) (j : Fin 2) (t : ℝ) :
    Function.Periodic (taper R) (t • spatialAxis j.succ) := by
  intro z
  simp [taper,zoom,spatialAxis,Pi.single_apply,Fin.succ_ne_zero]

theorem edge_shift (R : ℝ) (j : Fin 2) (t : ℝ) :
    Function.Periodic (edge R) (t • spatialAxis j.succ) :=
  mixed_periodic [0] (taper_shift R j t)

theorem trim_periods (R : ℝ) (loop : Periods ξ) : Periods (trim R ξ) := by
  intro j z
  change trim R ξ (z+turn j) = _
  have a : taper R (z+turn j) = taper R z := taper_shift R j period z
  have b : edge R (z+turn j) = edge R z := edge_shift R j period z
  have c : ξ (z+turn j) = ξ z := loop j z
  have d : repair ξ (z+turn j) = repair ξ z := repair_periods loop j z
  rw [trim,trim,a,b,c,d]

theorem trim_smooth (R : ℝ) (smooth : ContDiff ℝ ∞ ξ) : ContDiff ℝ ∞ (trim R ξ) :=
  ((taper_smooth R).smul smooth).sub ((edge_smooth R).smul (repair_smooth smooth))

theorem trim_eq (hR : 0 < R) (ξ : Space → State) (z : Space) (hz : |z 0| < R) :
    trim R ξ z = ξ z := by
  have germ : taper R =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [(isOpen_lt (continuous_apply 0).abs continuous_const).mem_nhds hz] with x hx
    apply gate.one_of_mem_closedBall
    change dist (zoom R x) 0 ≤ 1
    rw [Real.dist_eq,sub_zero,zoom,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hR]
    exact (inv_mul_le_iff₀ hR).mpr (by rw [mul_one]; exact hx.le)
  have slope : edge R z = 0 := by
    rw [edge,Chain.directional,germ.fderiv_eq,fderiv_const]; rfl
  rw [trim,germ.self_of_nhds,slope,zero_smul,one_smul,sub_zero]

theorem trim_zero (hR : 0 < R) (ξ : Space → State) (z : Space) (hz : 2*R < |z 0|) :
    trim R ξ z = 0 := by
  have germ : taper R =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 0).abs).mem_nhds hz] with x hx
    apply gate.zero_of_le_dist
    change 2 ≤ dist (zoom R x) 0
    rw [Real.dist_eq,sub_zero,zoom,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hR]
    exact (le_inv_mul_iff₀ hR).mpr (by rw [mul_comm]; exact hx.le)
  have slope : edge R z = 0 := by
    rw [edge,Chain.directional,germ.fderiv_eq,fderiv_const]; rfl
  rw [trim,germ.self_of_nhds,slope,zero_smul,zero_smul,sub_zero]

theorem trim_localized (hR : 0 < R) (smooth : ContDiff ℝ ∞ ξ) (loop : Periods ξ) :
    Localized (trim R ξ) :=
  ⟨trim_smooth R smooth,trim_periods R loop,2*R+1,fun z hz =>
    trim_zero hR ξ z (lt_of_lt_of_le (lt_add_one _) hz)⟩

private theorem transverse_zero {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ j : Fin 2, ∀ t : ℝ, Function.Periodic f (t • spatialAxis j.succ))
    (j : Fin 2) (z : Space) :
    fderiv ℝ f z (spatialAxis j.succ) = 0 := by
  let γ := fun t : ℝ => z+t • spatialAxis j.succ
  have d : HasDerivAt γ (spatialAxis j.succ) 0 := by
    simpa only [γ,one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (spatialAxis j.succ)).const_add z
  have a := ((hf.differentiable (by simp)) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 d
  have b : f ∘ γ = fun _ => f z := funext fun t => hp j t z
  rw [b] at a
  simpa only [γ,zero_smul,add_zero] using a.unique (hasDerivAt_const _ _)

theorem datumDiv_smul {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ j : Fin 2, ∀ t : ℝ, Function.Periodic f (t • spatialAxis j.succ))
    (smooth : ContDiff ℝ ∞ ξ) (z : Space) :
    datumDiv (fun y => f y • ξ y) z =
      f z * datumDiv ξ z + Chain.directional spatialAxis 0 f z * ξ z (mag 0) := by
  have h₁ : fderiv ℝ f z (Pi.single 1 1) = 0 := transverse_zero hf hp 0 z
  have h₂ : fderiv ℝ f z (Pi.single 2 1) = 0 := transverse_zero hf hp 1 z
  simp only [datumDiv,Fin.sum_univ_three,
    fderiv_smul (hf.differentiable (by simp) z) (smooth.differentiable (by simp) z),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,h₁,h₂,Chain.directional,spatialAxis]
  ring

theorem trim_solenoidal (R : ℝ) (smooth : ContDiff ℝ ∞ ξ) (loop : Periods ξ)
    (div : ∀ z, datumDiv ξ z = 0) (mass : IntegrableOn (datumDensity N ξ) cylinder) :
    ∀ z, datumDiv (trim R ξ) z = 0 := by
  intro z
  have split : datumDiv (trim R ξ) z = datumDiv (fun y => taper R y • ξ y) z -
      datumDiv (fun y => edge R y • repair ξ y) z := by
    have df := ((taper_smooth R).smul smooth).differentiable (by simp) z
    have dg := ((edge_smooth R).smul (repair_smooth smooth)).differentiable (by simp) z
    unfold trim
    simp only [datumDiv,fderiv_sub df dg,ContinuousLinearMap.sub_apply,
      PiLp.sub_apply,Finset.sum_sub_distrib]
  have axis : repair ξ z (mag 0) = 0 := congrFun (repair_axis ξ) z
  rw [split,datumDiv_smul (taper_smooth R) (taper_shift R) smooth,
    datumDiv_smul (edge_smooth R) (edge_shift R) (repair_smooth smooth),
    div,repair_div smooth loop div mass,axis,mul_zero,mul_zero,zero_add,add_zero,edge,sub_self]

/-- Derivatives of the gate of every fixed order are bounded independently
of the truncation length. The extra derivative falls only on the gate. -/
theorem taper_bound (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ R ≥ (1:ℝ), ∀ α : List (Fin 3), α.length ≤ N → ∀ x : Space,
      ‖mixed spatialAxis α (taper R) x‖ ≤ C ∧ ‖mixed spatialAxis α (edge R) x‖ ≤ C := by
  classical
  have hs : ContDiff ℝ ∞ (⇑gate : ℝ → ℝ) := gate.contDiff
  have h (n : ℕ) : ∃ M ≥ (0:ℝ), ∀ z : ℝ, ‖iteratedFDeriv ℝ n (⇑gate) z‖ ≤ M := by
    have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hc := gate.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) n
    obtain ⟨M,hM⟩ := (hs.continuous_iteratedFDeriv hn).bounded_above_of_compact_support hc
    exact ⟨max 0 M,le_max_left _ _,fun z => (hM z).trans (le_max_right _ _)⟩
  choose M hM hb using h
  let C := ∑ k ∈ Finset.range (N+2), M k
  refine ⟨C,Finset.sum_nonneg (fun k _ => hM k),?_⟩
  intro R hR α hα x
  have bound (β : List (Fin 3)) (hβ : β.length ≤ N+1) :
      ‖mixed spatialAxis β (taper R) x‖ ≤ C := by
    rw [taper,mixed_slots spatialAxis β (hs.comp (zoom R).contDiff),
      (zoom R).iteratedFDeriv_comp_right (contDiff_infty.mp hs β.length) x le_rfl]
    change ‖iteratedFDeriv ℝ β.length (⇑gate) (zoom R x)
      (fun i => zoom R (spatialAxis (slots β i)))‖ ≤ _
    have hd (j : Fin 3) : ‖zoom R (spatialAxis j)‖ ≤ 1 := by
      by_cases hj : j = 0
      · subst j
        simpa [zoom,spatialAxis,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hR)] using inv_le_one_of_one_le₀ hR
      · simp [zoom,spatialAxis,Pi.single_apply,hj,Ne.symm hj]
    have hprod : (∏ i : Fin β.length, ‖zoom R (spatialAxis (slots β i))‖) ≤ 1 := by
      simpa using Finset.prod_le_prod (s := Finset.univ)
        (fun i _ => norm_nonneg (zoom R (spatialAxis (slots β i)))) (fun i _ => hd (slots β i))
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans
      (((mul_le_of_le_one_right (norm_nonneg _) hprod).trans (hb _ _)).trans
        (Finset.single_le_sum (fun k _ => hM k) (Finset.mem_range.mpr (by omega))))
  exact ⟨bound α (by omega),bound (0::α) (by simp only [List.length_cons]; omega)⟩

end MHDFourCusp.MHD.CartesianEnergy.Solenoidal
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.trim_solenoidal
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.taper_bound
