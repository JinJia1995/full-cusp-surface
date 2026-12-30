import MHDFourCusp.TiltedRestart27Mean

/-!
# Square-integral bounds on the two-period cylinder

Translating by at most one period sends the period cell into two
adjacent copies. This proves a bound on the actual cylinder, also
for data which are not of bounded longitudinal support. No pointwise
Sobolev embedding or additional derivative is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Solenoidal
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open Chain (directional mixed)
open scoped ContDiff

private theorem shifted_period (j : Fin 2) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (z : Space) (hz : z ∈ cylinder) :
    ray j z t ∈ cylinder ∨ ray j z (t-1) ∈ cylinder := by
  have w (s : ℝ) : ray j z s j.succ = z j.succ+s*period := by
    simp [ray,turn,spatialAxis]
  have other (s : ℝ) (i : Fin 2) (hi : i ≠ j) :
      ray j z s i.succ ∈ Icc 0 (2*Real.pi) := by
    simpa [ray,turn,spatialAxis,Pi.single_apply,hi,Ne.symm hi] using hz i
  have old : z j.succ ∈ Icc 0 period := hz j
  have ll : 0 ≤ t*period := mul_nonneg ht.1 period_pos.le
  have uu : t*period ≤ period := mul_le_of_le_one_left period_pos.le ht.2
  by_cases h : z j.succ+t*period ≤ period
  · refine Or.inl ?_
    intro i
    by_cases e : i = j
    · subst i
      rw [w]
      exact ⟨add_nonneg old.1 ll,h⟩
    exact other t i e
  · refine Or.inr ?_
    intro i
    by_cases e : i = j
    · subst i
      rw [w]
      change _ ∈ Icc 0 period
      constructor <;> linarith only [not_le.mp h,old.2,uu]
    exact other (t-1) i e

/-- Uniform in both the translation and the longitudinal test interval. -/
theorem shifted_bound {g : Space → ℝ} {j : Fin 2} (hg : Continuous g)
    (pos : ∀ z, 0 ≤ g z) (hp : Function.Periodic g (turn j)) (hi : IntegrableOn g cylinder)
    (R t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ z in cell R, g (ray j z t)) ≤ 2 * ∫ z in cylinder, g z := by
  let G := cylinder.indicator g
  let h := fun s z => G (ray j z s)
  have ig : Integrable G := (integrable_indicator_iff measurable_cylinder).mpr hi
  have ih (s : ℝ) : Integrable (h s) :=
    ((measurePreserving_add_right volume (s • turn j)).integrable_comp
      ig.aestronglyMeasurable).mpr ig
  have mass (s : ℝ) : (∫ z, h s z) = ∫ z in cylinder, g z := by
    have q := (measurePreserving_add_right volume (s • turn j)).integral_comp
      (MeasurableEquiv.addRight (s • turn j)).measurableEmbedding G
    exact q.trans (integral_indicator measurable_cylinder)
  have positive (s : ℝ) (z : Space) : 0 ≤ h s z :=
    Set.indicator_nonneg (fun x _ => pos x) _
  have dom (z) (hz : z ∈ cell R) : g (ray j z t) ≤ h t z + h (t-1) z := by
    rcases shifted_period j t ht z (cell_subset _ hz) with a|a
    · have eq : h t z = g (ray j z t) := indicator_of_mem a _
      exact eq.symm.le.trans (le_add_of_nonneg_right (positive _ _))
    · have eq : h (t-1) z = g (ray j z t) := by
        change cylinder.indicator g (ray j z (t-1)) = _
        rw [indicator_of_mem a,← hp (ray j z (t-1))]
        rw [ray,ray,add_assoc,sub_smul,one_smul,sub_add_cancel]
      exact eq.symm.le.trans (le_add_of_nonneg_left (positive _ _))
  have cont : Continuous (fun z => g (ray j z t)) :=
    hg.comp (continuous_id.add continuous_const)
  have both := (ih t).add (ih (t-1))
  refine (setIntegral_mono_on cont.integrableOn_Icc both.integrableOn measurableSet_Icc dom).trans ?_
  refine (setIntegral_le_integral both (ae_of_all _ (fun z =>
    add_nonneg (positive _ z) (positive _ z)))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (ih t) (ih (t-1)),mass,mass,two_mul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mean_sq (u : ℝ → E) (hu : Continuous u) :
    ‖∫ t in (0:ℝ)..1, u t‖^2 ≤ ∫ t in Icc (0:ℝ) 1, ‖u t‖^2 := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  have e : ‖∫ t in Icc (0:ℝ) 1, u t‖ ≤ ∫ t in Icc (0:ℝ) 1, ‖u t‖ :=
    norm_integral_le_integral_norm _
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans ?_
  let a := ∫ t in Icc (0:ℝ) 1, ‖u t‖
  have hf : IntegrableOn (fun t => ‖u t‖^2) (Icc (0:ℝ) 1) := (hu.norm.pow 2).integrableOn_Icc
  have hc : IntegrableOn (fun _ : ℝ => a^2) (Icc (0:ℝ) 1) := continuous_const.integrableOn_Icc
  have le : (∫ t in Icc (0:ℝ) 1, (2*a)*‖u t‖) ≤
      ∫ t in Icc (0:ℝ) 1, ‖u t‖^2+a^2 :=
    setIntegral_mono_on (hu.norm.integrableOn_Icc.const_mul _) (hf.add hc) measurableSet_Icc
      (fun t _ => by nlinarith only [sq_nonneg (a-‖u t‖)])
  rw [integral_const_mul,integral_add hf hc,setIntegral_const,Real.volume_real_Icc] at le
  norm_num only [sub_zero,max_eq_left zero_le_one,one_smul] at le
  change a^2 ≤ _
  change 2*a*a ≤ _ + a^2 at le
  linarith only [le]

theorem sweep_mass {f : Space → E} {j : Fin 2} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (turn j))
    (hi : IntegrableOn (fun z => ‖f z‖^2) cylinder)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) {A : ℝ}
    (cap : ∀ t ∈ Icc (0:ℝ) 1, |k t| ≤ A) :
    IntegrableOn (fun z => ‖sweep j k f z‖^2) cylinder ∧
      (∫ z in cylinder, ‖sweep j k f z‖^2) ≤ (2*A^2) * ∫ z in cylinder, ‖f z‖^2 := by
  let H := fun z t => A^2 * ‖f (ray j z t)‖^2
  let B := (2*A^2) * ∫ z in cylinder, ‖f z‖^2
  have cs := (sweep_smooth j hk hf).continuous.norm.pow 2
  apply exhaust_bound cs.continuousOn (fun _ _ => sq_nonneg _)
  intro R _
  have cont : Continuous (Function.uncurry H) :=
    continuous_const.mul ((hf.continuous.comp (ray_diff j).continuous).norm.pow 2)
  have int : Integrable (Function.uncurry H)
      ((volume.restrict (cell R)).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have point (z : Space) : ‖sweep j k f z‖^2 ≤ ∫ t in Icc (0:ℝ) 1, H z t := by
    let u := fun t => k t • f (ray j z t)
    have cu : Continuous u :=
      hk.continuous.smul (hf.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const)))
    refine (mean_sq u cu).trans ?_
    have ch : Continuous (H z) := cont.comp (continuous_const.prodMk continuous_id)
    refine setIntegral_mono_on (cu.norm.pow 2).integrableOn_Icc ch.integrableOn_Icc
      measurableSet_Icc ?_
    intro t ht
    unfold u
    rw [norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (cap t ht) 2) (sq_nonneg _)
  refine (setIntegral_mono_on cs.integrableOn_Icc int.integral_prod_left measurableSet_Icc
    (fun z _ => point z)).trans ?_
  change (∫ z in cell R, ∫ t in Icc (0:ℝ) 1, H z t) ≤ B
  rw [integral_integral_swap int]
  have cost (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (∫ z in cell R, H z t) ≤ B := by
    have loop : Function.Periodic (fun z => ‖f z‖^2) (turn j) := fun z => congrArg (fun a : E => ‖a‖^2) (hp z)
    have e := shifted_bound (hf.continuous.norm.pow 2) (fun _ => sq_nonneg _) loop hi R t ht
    unfold H B
    rw [integral_const_mul,show (2*A^2) = A^2*2 by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_left e (sq_nonneg _)
  refine (setIntegral_mono_on int.integral_prod_right
    (continuous_const (y := B)).integrableOn_Icc measurableSet_Icc cost).trans ?_
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,one_smul]

/-- A longitudinally constant spatial flux cannot have finite mass
on the cylinder unless it vanishes. -/
theorem constant_zero {b : ℝ}
    (h : IntegrableOn (fun _ : Space => b^2) cylinder) : b = 0 := by
  by_contra hb
  let M := ∫ _ : Space in cylinder, b^2
  let c := 2*period^2*b^2
  have hc : 0 < c := by have := period_pos; unfold c; positivity
  obtain ⟨R,hR⟩ := exists_nat_gt (M/c)
  have bound : (∫ _ : Space in cell R, b^2) ≤ M :=
    setIntegral_mono_set h (ae_of_all _ (fun _ => sq_nonneg _)) (cell_subset R).eventuallyLE
  have val : volume.real (cell R) = 2 * R * period^2 := by
    rw [cell,measureReal_def,Real.volume_Icc_pi_toReal (ordered (Nat.cast_nonneg R)),
      Fin.prod_univ_three]
    have width (j : Fin 2) : top R j.succ - bottom R j.succ = period := by
      rw [top_y,bottom_y,sub_zero]; rfl
    rw [show top R 1 - bottom R 1 = period from width 0,
      show top R 2 - bottom R 2 = period from width 1,top_zero,bottom_zero]
    ring
  rw [setIntegral_const,val,smul_eq_mul] at bound
  have strict := (div_lt_iff₀ hc).mp hR
  unfold c at strict
  linarith only [bound,strict]

end MHDFourCusp.MHD.CartesianEnergy.Solenoidal
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.sweep_mass
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.constant_zero
