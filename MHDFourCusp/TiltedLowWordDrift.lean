import MHDFourCusp.TiltedCutSobolev
import TimePoint

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology MeasureTheory
open PressureRows (Chart)
open PressureEnergy (Box event vec)
open Recovery.Product (pulledStateJet pulledScaledDensity pulledScaledSize)
open scoped ContDiff

private abbrev Geom := Normal.Geometry (Fin 2)
private abbrev Res := Normal.State (Fin 2) State

/-- This is exactly the amplitude scaling in the verified density. -/
def lowCutScale (ε : ℝ) : Q →L[ℝ] Q :=
  (ContinuousLinearMap.fst ℝ State (Geom × Res)).prod
    ((((ε • ContinuousLinearMap.fst ℝ Geom Res).prod
      (ContinuousLinearMap.snd ℝ Geom Res))).comp
      (ContinuousLinearMap.snd ℝ State (Geom × Res)))

theorem lowCutScale_apply (ε : ℝ) (w : Q) :
    lowCutScale ε w = SmallDensity.scaled ε w := rfl

theorem lowCutScale_norm_lower {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) (w : Q) :
    ε * ‖w‖ ≤ ‖lowCutScale ε w‖ := by
  change ε*‖w‖ ≤ ‖(w.1, ε • w.2.1, w.2.2)‖
  simp only [Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos he]
  rw [mul_max_of_nonneg _ _ he.le, mul_max_of_nonneg _ _ he.le]
  exact max_le_max (mul_le_of_le_one_left (by positivity) h1)
    (max_le_max le_rfl (mul_le_of_le_one_left (by positivity) h1))

private theorem cut_jet_append (α β : Word) (f : Point → Q) :
    jet (α++β) f = jet β (jet α f) := by
  induction α generalizing f with
  | nil => rfl
  | cons j α ih =>
    rw [List.cons_append,jet_cons,jet_cons,ih]

/-- All words needed to embed the time derivative of a word through
order thirteen still have unit weight. -/
theorem cut_scaled_word_density
    (q : Chart) (F : Point → Point) (x : Point) (α : Word) (N : ℕ) (ε m : ℝ)
    (hm : 0 < m) (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (ha : 0 < α.length) (h16 : α.length ≤ 16) (hN : α.length ≤ N) :
    q.J (F x) * ‖lowCutScale ε (pulledStateJet q F α x)‖^2 ≤
      pulledScaledDensity q F ε N m x := by
  have hp : Recovery.Product.power α = 0 := by
    have hα : (α.length : ℝ) ≤ 16 := by exact_mod_cast h16
    rw [Recovery.Product.power_eq,max_eq_left]
    linarith only [Recovery.Product.degree_hi α,hα]
  have hb := (Recovery.Product.pulled_scaled_geometry_and_state q F ε x
    hm hJ hJ1 ha hN).2
  rw [hp,Real.rpow_zero,one_mul,← lowCutScale_apply] at hb
  have hsq := pow_le_pow_left₀
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hb 2
  have hd : 0 ≤ pulledScaledDensity q F ε N m x := by
    apply Finset.sum_nonneg
    intro β _
    exact mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ))
  rwa [mul_pow,Real.sq_sqrt hJ,pulledScaledSize,Real.sq_sqrt hd] at hsq

/-- Fixed-cut Sobolev applied to an arbitrary low word of the actual
pulled state, with the same scaled energy and no derivative of the
minimum. Unlike the top-order estimates, this needs no commutation
with the clock: the time letter is taken in the pulled variables. -/
theorem cut_low_word_from_scaled_energy (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (F : Point → Point) (s m ε : ℝ) (N : ℕ)
      (U : Set Point) (β : Word),
      0 < m → 16 ≤ N → 0 < β.length → β.length ≤ 14 →
      (∀ z : Cell b, m ≤ q.J (F (event s z))) →
      (∀ z : Cell b, q.J (F (event s z)) ≤ 1) →
      IsOpen U → (∀ z : Cell b, event s z ∈ U) → ContDiffOn ℝ ∞ (state q ∘ F) U →
      Integrable (fun z : Cell b => pulledScaledDensity q F ε N m (event s z))
        (Cusp.Cell.cellVolume b.lo b.hi) →
      ∀ z : Cell b, Real.sqrt m * ‖lowCutScale ε (pulledStateJet q F β (event s z))‖ ≤
        C * Real.sqrt (∫ y : Cell b, pulledScaledDensity q F ε N m (event s y)
          ∂Cusp.Cell.cellVolume b.lo b.hi) := by
  obtain ⟨C,hC,h⟩ := cut_minimum_weighted_sobolev b hwidth
  refine ⟨C,hC,?_⟩
  intro q F s m ε N U β hm hN hβ h14 hj hj1 ho hu hs hInt z
  let L := fun y : Cell b => event s y
  have hL : Continuous L := Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
  let z₀ : Cell b := ⟨b.lo,left_mem_Icc.mpr b.sides⟩
  obtain ⟨f,hf,hEq⟩ := extend_smooth_near_compact (state q ∘ F)
    (isCompact_range hL) ⟨L z₀,⟨z₀,rfl⟩⟩ ho (by rintro _ ⟨y,rfl⟩; exact hu y) hs
  let fP := lowCutScale ε ∘ f
  have hfP : ContDiff ℝ ∞ fP := (lowCutScale ε).contDiff.comp hf
  have hjet : ContDiff ℝ ∞ (jet β fP) :=
    contDiff_iff_contDiffAt.mpr fun _ => jet_smooth hfP.contDiffAt β
  have hG (α : Word) (y : Cell b) :
      jet α (jet β fP) (event s y) =
        lowCutScale ε (pulledStateJet q F (β++α) (event s y)) := by
    rw [← cut_jet_append]
    change jet (β++α) (fun p => lowCutScale ε (f p)) (event s y) = _
    rw [jet_linear hf.contDiffAt (lowCutScale ε)]
    exact congrArg (lowCutScale ε) ((jet_congr (hEq (L y) ⟨y,rfl⟩) (β++α)).self_of_nhds)
  have hG₀ := hG [] z
  rw [List.append_nil] at hG₀
  change jet β fP (event s z) = _ at hG₀
  rw [← hG₀]
  apply h s m _ (fun y => q.J (F (event s y))) (jet β fP) hm.le hj hjet _ z
  intro α hα _
  have hJc : Continuous (fun y : Cell b => q.J (F (event s y))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hs.contDiffAt (ho.mem_nhds (hu y))).snd.fst.fst.continuousAt.comp
      (f := L) hL.continuousAt
  have hCj := (Composition.smooth Cartesian.e α hjet).continuous.comp hL
  have hIntJ : Integrable (fun y : Cell b =>
      q.J (F (event s y)) * ‖jet α (jet β fP) (event s y)‖^2)
      (Cusp.Cell.cellVolume b.lo b.hi) :=
    (hJc.mul (hCj.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨hIntJ, integral_mono hIntJ hInt fun y => ?_⟩
  rw [hG]
  exact cut_scaled_word_density q F _ _ N ε m hm (hm.le.trans (hj y)) (hj1 y)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)

private def lowCutPath {b : Box} (q : Chart) (F : Point → Point) (β : Word) (z : Cell b)
    (ε : ℝ) (t : ℝ) :=
  lowCutScale ε (pulledStateJet q F β (event t z))

private theorem lowCutPath_deriv {b : Box} (q : Chart) (F : Point → Point)
    (β : Word) (z : Cell b) (ε t : ℝ)
    (h : ContDiffAt ℝ ∞ (state q ∘ F) (event t z)) :
    HasDerivAt (lowCutPath q F β z ε)
      (lowCutScale ε (pulledStateJet q F (β++[none]) (event t z))) t := by
  have ht : HasDerivAt (fun s => event s z) (vec .t) t := by
    simpa only [one_smul] using
      ((hasDerivAt_id' t).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
  have hd := ((jet_smooth h β).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ht
  have hV : HasDerivAt (fun s => pulledStateJet q F β (event s z))
      (pulledStateJet q F (β++[none]) (event t z)) t := by
    simpa only [pulledStateJet,cut_jet_append] using hd
  exact (lowCutScale ε).hasFDerivAt.comp_hasDerivAt t hV

/-- From the integrated energy and the fixed-cut clock, propagate all
low words on the same pulled prefix. The integral retains the
entrance value of the minimum. No compression lower bound at
nonminimizing labels is needed. -/
theorem lowWord_drift_from_tilted_energy (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Chart) (F : Point → Point) (ε E c : ℝ) (N : ℕ),
      0 < ε → ε ≤ 1 → 0 ≤ E → 16 ≤ N →
      (let m := cutMinimum b (q.J ∘ F); Time.Clock m b.start b.stop c) →
      (∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, q.J (F (event s z)) ≤ 1) →
      (∀ s ∈ Icc b.start b.stop, ∃ U : Set Point, IsOpen U ∧
        (∀ z : Cell b, event s z ∈ U) ∧ ContDiffOn ℝ ∞ (state q ∘ F) U) →
      (∀ s ∈ Icc b.start b.stop,
        let m := cutMinimum b (q.J ∘ F) s
        let d := fun z : Cell b => pulledScaledDensity q F ε N m (event s z)
        Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E) →
      ∀ t ∈ Icc b.start b.stop, ∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖pulledStateJet q F β (event t z) -
          pulledStateJet q F β (event b.start z)‖ ≤
          (2*C*Real.sqrt E/(c*ε)) *
            (Real.sqrt (cutMinimum b (q.J ∘ F) b.start) -
              Real.sqrt (cutMinimum b (q.J ∘ F) t)) := by
  obtain ⟨C,hC,hcut⟩ := cut_low_word_from_scaled_energy b hwidth
  refine ⟨C,hC,?_⟩
  intro q F ε E c N hε hε1 hE hN hclock hj1 hU hEnergy t ht z β hβ
  let m := cutMinimum b (q.J ∘ F)
  have hclock' : Time.Clock m b.start b.stop c := hclock
  let p := lowCutPath q F β z ε
  have hS (s : ℝ) (hs : s ∈ Icc b.start b.stop) :
      ContDiffAt ℝ ∞ (state q ∘ F) (event s z) := by
    obtain ⟨U,ho,hz,hs'⟩ := hU s hs
    exact hs'.contDiffAt (ho.mem_nhds (hz z))
  have hp : ContinuousOn p (Icc b.start b.stop) :=
    fun s hs => (lowCutPath_deriv q F β z ε s (hS s hs)).continuousAt.continuousWithinAt
  have hpd (s : ℝ) (hs : s ∈ Ico b.start b.stop) :
      ∃ v, HasDerivWithinAt p v (Ici s) s ∧ ‖v‖ ≤ C*Real.sqrt E/Real.sqrt (m s) := by
    let hs' := Ico_subset_Icc_self hs
    have hm := hclock'.pos s hs'
    obtain ⟨U,ho,hu,hf⟩ := hU s hs'
    have hL : Continuous (fun y : Cell b => event s y) :=
      Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
    have hJ : Continuous (cutLevel b (q.J ∘ F) s) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (hf.contDiffAt (ho.mem_nhds (hu y))).snd.fst.fst.continuousAt.comp
        (f := fun y : Cell b => event s y) hL.continuousAt
    have hne : Nonempty (Cell b) := ⟨⟨b.lo,left_mem_Icc.mpr b.sides⟩⟩
    letI := hne
    have hmJ (y : Cell b) : m s ≤ q.J (F (event s y)) :=
      (isCompact_range hJ).isLeast_sInf (range_nonempty _ ) |>.2 ⟨y,rfl⟩
    have hh := hcut q F s (m s) ε N U (β++[none]) hm hN (by simp)
      (by simp only [List.length_append,List.length_singleton]; omega)
      hmJ (hj1 s hs') ho hu hf (hEnergy s hs').1 z
    refine ⟨_,(lowCutPath_deriv q F β z ε s (hS s hs')).hasDerivWithinAt,?_⟩
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hm)).mpr
    rw [mul_comm _ (Real.sqrt (m s))]
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEnergy s hs').2) hC)
  have hStep := hclock'.point_div (mul_nonneg hC (Real.sqrt_nonneg E)) hp hpd le_rfl ht.1 ht.2
  change ‖lowCutScale ε (pulledStateJet q F β (event t z)) -
     lowCutScale ε (pulledStateJet q F β (event b.start z))‖ ≤ _ at hStep
  rw [← map_sub] at hStep
  have hb := (lowCutScale_norm_lower hε hε1 _).trans hStep
  rw [mul_comm ε] at hb
  refine ((le_div_iff₀ hε).mpr hb).trans_eq ?_
  field_simp [hε.ne',hclock'.rate.ne']
  <;> ring

/-- Pass from the cutoff energy to the full cut for Sobolev.
On the region where the weight is not one, only the ordinary physical
collar bound is used. There is no second factor on the cutoff energy. -/
theorem cut_scaled_energy_without_cutoff (b : Box) (q : Chart) (F : Point → Point)
    (s ε m C : ℝ) (N : ℕ) (hC : 0 ≤ C) (hm : 0 < m)
    (hJ : ∀ z : Cell b, 0 ≤ q.J (F (event s z)))
    (hInt : Integrable (fun z : Cell b => pulledScaledDensity q F ε N m (event s z))
      (Cusp.Cell.cellVolume b.lo b.hi))
    (hIntCut : Integrable (fun z : Cell b => b.weight z *
        pulledScaledDensity q F ε N m (event s z)) (Cusp.Cell.cellVolume b.lo b.hi))
    (hCollar : ∀ z : Cell b, b.weight z < 1 →
      pulledScaledDensity q F ε N m (event s z) ≤ C) :
    (∫ z : Cell b, pulledScaledDensity q F ε N m (event s z)
      ∂Cusp.Cell.cellVolume b.lo b.hi) ≤
      b.mass (pulledScaledDensity q F ε N m) s +
        (Cusp.Cell.cellVolume b.lo b.hi).real univ * C := by
  let ν := Cusp.Cell.cellVolume b.lo b.hi
  let d := fun z : Cell b => pulledScaledDensity q F ε N m (event s z)
  have hpos (z : Cell b) : 0 ≤ d z :=
    Finset.sum_nonneg fun β _ => mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ (hJ z)))
  have hpt (z : Cell b) : d z ≤ b.weight z * d z + C := by
    by_cases h : b.weight z < 1
    · exact (hCollar z h).trans (le_add_of_nonneg_left
        (mul_nonneg (sq_nonneg _) (hpos z)))
    · exact (le_mul_of_one_le_left (hpos z) (le_of_not_gt h)).trans
        (le_add_of_nonneg_right hC)
  have hcInt : Integrable (fun _ : Cell b => C) ν := integrable_const _
  have hd := integral_mono hInt (hIntCut.add hcInt) hpt
  change _ ≤ ∫ z : Cell b,
    b.weight z * pulledScaledDensity q F ε N m (event s z) + C ∂ν at hd
  rw [integral_add hIntCut hcInt,integral_const,smul_eq_mul] at hd
  have hr : (∫ z : Cell b, b.weight z * pulledScaledDensity q F ε N m (event s z) ∂ν) =
      b.mass (pulledScaledDensity q F ε N m) s := by
    unfold ν Cusp.Cell.cellVolume PressureEnergy.Box.mass
    rw [integral_subtype_comap measurableSet_Icc
      (fun x : PressureEnergy.Space => b.weight x * pulledScaledDensity q F ε N m (event s x))]
  rw [hr] at hd
  exact hd

/-- The low-word increment is much smaller than the entrance
bootstrap tolerance on the actual time scale. Only the entry minimum
and the lower compression rate enter this numerical comparison. -/
theorem tilted_drift_entry_scale {E C H c₀ : ℝ} (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hc₀ : 0 < c₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ m₀ c : ℝ, 0 ≤ m₀ → m₀ ≤ H*ε^50 →
      c₀*ε ≤ c → (2*C*Real.sqrt E/(c*ε))*Real.sqrt m₀ ≤ ε^5 := by
  let A := 2*C*Real.sqrt E*Real.sqrt H/c₀
  have hN : 0 ≤ 2*C*Real.sqrt E := by positivity
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, A*ε^18 < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul (continuous_id.pow 18)).continuousAt.eventually_lt
        continuousAt_const (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hsmall] with ε he hε
  change 0 < ε at he
  intro m₀ c hm₀ hm hcr
  have hcp : 0 < c := (mul_pos hc₀ he).trans_le hcr
  have hs : Real.sqrt m₀ ≤ Real.sqrt H*ε^25 := by
    have hb := Real.sqrt_le_sqrt hm
    rw [Real.sqrt_mul hH,show ε^50=(ε^25)^2 by ring,Real.sqrt_sq (pow_nonneg he.le _)] at hb
    exact hb
  have ht : c₀*ε^2 ≤ c*ε := by
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcr he.le
  have hd := div_le_div_of_nonneg_left hN (mul_pos hc₀ (pow_pos he 2)) ht
  calc
    _ ≤ (2*C*Real.sqrt E/(c₀*ε^2))*(Real.sqrt H*ε^25) :=
      mul_le_mul hd hs (Real.sqrt_nonneg _) (by positivity)
    _ = (A*ε^18)*ε^5 := by
      dsimp only [A]
      field_simp [he.ne',hc₀.ne']
      <;> ring
    _ ≤ ε^5 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hε.le (pow_pos he 5).le

end MHDFourCusp.MHD.PressureWord.Top
