import MHDFourCusp.GeneralPropagation
import MHDFourCusp.GeneralUnrestricted
import MHDFourCusp.LabelExpansion

/-!
# Localization inputs on every smooth development with the original data

The estimates for position, spacing, both horizontal derivatives, the
time derivative and the physical amplitude use one and the same chart.
No estimate, range hypothesis, chart equation or lower bound for the
spacing is imposed on the development.
-/

set_option autoImplicit false
set_option maxHeartbeats 690000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Triple
open PlaneRays (Background X α Entrance)
open PlaneFlow (Below Slope)
open PlaneEquations (Point SolutionAt amplitude)
open Interaction (spacing)
open scoped ContDiff

theorem spacing_components {b : ℝ} {φ : ℝ → State} {a₀ τ : Family → ℝ}
    (hb : b ∈ fields) (h : InitialTest (background b) φ a₀ τ)
    {i : Family} {a t ε E : ℝ} {J : Point → ℝ}
    (hs : ContDiffAt ℝ ∞ J (t,a))
    (hj : ‖lift (0,1) J (t,a) - spacingJet b φ i ε t a‖ ≤ E*ε^2)
    (hr : ‖lift (0,1) (Mixed.time J) (t,a) -
          (ε • Triple.trace (compression (background b) φ i) a +
            ε^2 • Triple.trace (Q b φ i) a)‖ ≤ E*ε^3) :
    let d := timingData hb h i
    d.Spacing E ε t a (J (t,a)) ∧
    d.First E ε t a (deriv (fun y => J (t,y)) a) ∧
    d.Second E ε t a (deriv (deriv (fun y => J (t,y))) a) ∧
    d.TimeRate E ε a (fderiv ℝ J (t,a) (1,0)) := by
  rw [lift_trace hs] at hj
  have hv := scalar_le.mp hj
  simp only [spacingJet,constant,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,zero_add,smul_eq_mul] at hv
  exact ⟨hv.1,hv.2.1,hv.2.2,(scalar_le.mp hr).1⟩

theorem profile_estimates {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a₀ τ : P → Family → ℝ} {R A s L : ℝ}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a₀ p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0)
    (ha : R*17 < A) (ht : 4*A < s) (hl : 0 ≤ L) :
    ∃ E > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U, Slope T → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      (∀ z, Below T z → SolutionAt (b p) U z) →
      (∀ z, Below T z → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U y) →
      ∀ z, Below T z → s ≤ z.1 → z.1 ≤ L/ε → ∀ i, |α U i z| ≤ A →
        let a := α U i z
        let J := spacing (X U i)
        let d := timingData (hb p) (hm p) i
        d.Spacing E ε z.1 a (J (z.1,a)) ∧
        d.First E ε z.1 a (deriv (fun y => J (z.1,y)) a) ∧
        d.Second E ε z.1 a (deriv (deriv (fun y => J (z.1,y))) a) ∧
        d.TimeRate E ε a (fderiv ℝ J (z.1,a) (1,0)) ∧
        d.Position E ε z.1 a z.2 ∧
        d.Wave (genuine i (background (b p))) E ε a (amplitude i U (X U i) (z.1,a)) := by
  obtain ⟨r,hR,hk,hv,hz,hK⟩ := convex_tube
  let K := Metric.cthickening r (background '' fields)
  have hbk (p) : background (b p) ∈ K :=
    hK _ (hb p) (Metric.mem_closedBall_self hR.le)
  have hA : R ≤ A := by linarith only [hr,ha]
  have hA' : R * Entry.radius (1/2) 3 < A := by norm_num [Entry.radius]; exact ha
  have e : Entrance K s A (1/2) := ⟨zone_gap hz,by linarith only [hr,ha],by norm_num,
    by linarith only [ht]⟩
  have h := fun p => (hm p).profile
  have cap' := capped_background hb hc h hf hr hs hk hz hR hK hl
  obtain ⟨C,hC,pos⟩ := position_expansion hb hc h hf hr hs hk hv hz hbk e hA' hA ht hl
  obtain ⟨D,hD,sp⟩ := propagate_spacing hb hc h hf hr hs hk hv hz hbk e hA' hA ht hl
  obtain ⟨B,hB,prior⟩ := regular_estimates hb hc h hf hr hs 2 (by decide : 2 ≤ 3)
    (A := A) (by norm_num; exact ha) ht hl
  let E := max B (max C D)
  have hw : B ≤ E ∧ C ≤ E ∧ D ≤ E := by rw [← max_le_iff,← max_le_iff]
  refine ⟨E,hB.trans_le hw.1,?_⟩
  filter_upwards [cap',pos,sp,prior,self_mem_nhdsWithin] with ε capB hpos hj hp he
  have he' : 0 < ε := he
  intro p T U slope positive h₀ sol smooth z below t l i hi
  obtain ⟨bg,ok,sub⟩ := capB p T U slope positive h₀ sol smooth
  have small := sub z below l
  have len := (sub_le_self z.1 e.time_pos.le).trans l
  have hx := hpos p _ U bg ok h₀ z small t len i hi
  obtain ⟨hJ,hT⟩ := hj p _ U bg ok h₀ z small t len i hi
  have hsmooth := (smooth_ray bg small i (right_mem_Icc.mpr small.1)).self_of_nhds.2.1
  obtain ⟨a₁,a₂,a₃,a₄⟩ := spacing_components (i := i) (hb p) (hm p) hsmooth
    (hJ.trans (mul_le_mul_of_nonneg_right hw.2.2 (sq_nonneg _)))
    (hT.trans (mul_le_mul_of_nonneg_right hw.2.2 (pow_nonneg he'.le 3)))
  have hv' := ((hp p T U slope positive h₀ sol smooth z below l).2.2.2 t).2 i hi
  refine ⟨a₁,a₂,a₃,a₄,hx.trans (mul_le_mul_of_nonneg_right hw.2.1 he'.le),?_⟩
  let g := genuine i (background (b p))
  change |amplitude i U (X U i) (z.1,α U i z) -
    ε * (g * deriv (projection (b p) (φ p) i) (α U i z) / g)| ≤ E * ε^2
  rw [mul_div_cancel_left₀ _ (genuine_ne i (background_oblique (hb p)))]
  exact hv'.1.trans (mul_le_mul_of_nonneg_right hw.1 (sq_nonneg _))

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.profile_estimates
