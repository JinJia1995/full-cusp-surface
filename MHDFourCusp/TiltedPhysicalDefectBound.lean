import MHDFourCusp.EntrancePhysicalDefect
import DefectBound

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 1800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set
open PressureRows (Chart D Axis dy db)
open Divergence (dt)
open scoped ContDiff

private def fluxForm (i : Fin 3) (u : State) : State →L[ℝ] State →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ State State (State →L[ℝ] ℝ)) (metric u) (symbol i u)

private theorem fluxForm_eval (i : Fin 3) (u w : State) :
    fluxForm i u w w = metric u w (symbol i u w) := metric_comm u _ _

private theorem fluxForm_smooth (i : Fin 3) {u : State} (hu : u ∈ Ω) :
    ContDiffAt ℝ 1 (fluxForm i) u := by
  unfold fluxForm
  exact (contDiffAt_const.clm_apply ((metric_smooth hu).of_le (by simp))).clm_apply
    ((symbol_smooth i hu).of_le (by simp))

private theorem tested_state_deriv_bound (q : Chart) (p d : Point) (w : State)
    (h : PressureWord.Smooth q p) {f : State → State →L[ℝ] State →L[ℝ] ℝ}
    (hf : ContDiffAt ℝ 1 f (q.U p)) {L : ℝ}
    (hL : StripNorm.derivativeNorm f (q.U p) ≤ L) :
    |D d (fun y => f (q.U y) w w) p| ≤ L * ‖D d q.U p‖ * ‖w‖^2 := by
  let ev := (ContinuousLinearMap.apply ℝ ℝ w).comp
    (ContinuousLinearMap.apply ℝ (State →L[ℝ] ℝ) w)
  have hu := h.U.differentiableAt (by simp)
  have hd := hf.differentiableAt le_rfl
  change |fderiv ℝ (ev ∘ f ∘ q.U) p d| ≤ L * ‖D d q.U p‖ * ‖w‖^2
  rw [fderiv_comp p ev.differentiableAt (hd.comp p hu),
    fderiv_comp p hd hu]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  rw [show fderiv ℝ (⇑ev) ((f ∘ q.U) p) = ev from ContinuousLinearMap.fderiv (𝕜 := ℝ) (x := f (q.U p)) ev]
  change |fderiv ℝ f (q.U p) (D d q.U p) w w| ≤ _
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  exact ((fderiv ℝ f (q.U p) (D d q.U p)).le_opNorm₂ w w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((StripNorm.derivativeNorm_bound f (q.U p) (le_refl ‖D d q.U p‖)).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
      (norm_nonneg _)) (norm_nonneg _))

/-- Only actual physical first jets enter the metric-defect coefficient.
No bound on a derivative of spacing, tilt, or the normalized eigensystem
appears. The chosen coefficient is independent of the tested word. -/
theorem physical_defect_compact_raw (K : Set State) (hK : IsCompact K) (hΩ : K ⊆ Ω) :
    ∃ L ≥ (0 : ℝ), ∀ (q : Chart) (p : Point) (w : State),
      PressureWord.Smooth q p → q.U p ∈ K →
      |physicalCoefficientDivergence q p w| ≤
        L * (q.J p * (‖D dt q.U p‖ + ∑ i : Axis, ‖D (dy i) q.U p‖) +
          (1 + |D dt q.Φ p| + ∑ i : Axis, |q.K i p|) * ‖D db q.U p‖) * ‖w‖^2 := by
  have hM : ContinuousOn (fun u => StripNorm.derivativeNorm metric u) K := fun u hu =>
    (StripNorm.derivativeNorm_continuous
      ((metric_smooth (hΩ hu)).of_le (by simp))).continuousWithinAt
  have hF (i : Fin 3) : ContinuousOn (fun u => StripNorm.derivativeNorm (fluxForm i) u) K := fun u hu =>
    (StripNorm.derivativeNorm_continuous (fluxForm_smooth i (hΩ hu))).continuousWithinAt
  obtain ⟨M,hM⟩ := hK.bddAbove_image hM
  choose N hN using fun i : Fin 3 => hK.bddAbove_image (hF i)
  let L := max 0 M + ∑ i : Fin 3, max 0 (N i)
  have hpos : 0 ≤ L := add_nonneg (le_max_left _ _) (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  have hLM : M ≤ L := (le_max_right _ _).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _))
  have hLN (i : Fin 3) : N i ≤ L := (le_max_right _ _).trans <|
    (Finset.single_le_sum (f := fun j : Fin 3 => max 0 (N j))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (le_max_left _ _))
  refine ⟨L,hpos,?_⟩
  intro q p w h hp
  let k := fun d => L * ‖D d q.U p‖ * ‖w‖^2
  have hQ (d : Point) : |D d (physMass q w) p| ≤ k d :=
    tested_state_deriv_bound q p d w h ((metric_smooth (hΩ hp)).of_le (by simp))
      ((hM ⟨q.U p,hp,rfl⟩).trans hLM)
  have hflux (i : Fin 3) (d : Point) :
      |D d (fun y => metric (q.U y) w (symbol i (q.U y) w)) p| ≤ k d := by
    simp only [← fluxForm_eval]
    exact tested_state_deriv_bound q p d w h (fluxForm_smooth i (hΩ hp))
      ((hN i ⟨q.U p,hp,rfl⟩).trans (hLN i))
  have hN' : |D db (physNormal q w) p| ≤ k db := hflux 0 db
  have hS (i : Axis) (d : Point) : |D d (physSide q w i) p| ≤ k d := hflux i.succ d
  have h1 : |q.J p * (D dt (physMass q w) p + ∑ i, D (dy i) (physSide q w i) p)| ≤
      q.J p * (k dt + ∑ i : Axis, k (dy i)) := by
    rw [abs_mul, abs_of_pos h.valid.positive]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (hQ dt) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => hS i (dy i))))) h.valid.positive.le
  have h2 : |D dt q.Φ p * D db (physMass q w) p| ≤ |D dt q.Φ p| * k db := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hQ db) (abs_nonneg _)
  have h3 : |∑ i : Axis, q.K i p * D db (physSide q w i) p| ≤ ∑ i : Axis, |q.K i p| * k db := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hS i db) (abs_nonneg _)
  unfold physicalCoefficientDivergence
  refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 hN')) h2)) h3)).trans_eq ?_
  simp only [Fin.sum_univ_two, k]
  ring

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.physical_defect_compact_raw
