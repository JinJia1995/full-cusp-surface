import MHDFourCusp.TiltedRawUnscaled
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! View the active numerator as a smooth finite-dimensional
function of raw jets in physical units. Its Lipschitz constant on a
fixed compact convex range is independent of the amplitude. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set
open PressureRows (Chart Eigen D db Args Axis Bundle)
open scoped ContDiff

abbrev RawRateSlice := Args × ℝ × Bundle
abbrev RawRateInput := ℝ × RawRateSlice × RawRateSlice × State

def rawRateInput (q : Chart) (ε : ℝ) (p : Point) : RawRateInput :=
  (ε,(q.args p,q.J p,fun i => q.W i p),
    ((D db q.U p,fun i => D db (q.K i) p),D db q.J p,fun i => D db (q.W i) p),
    D db (D db q.U) p)

def rawRateEval (e : Eigen) (z : RawRateInput) : ℝ :=
  let b := z.2.1
  let a := z.2.2.1
  let Z := a.1.1-z.1 • e.vector b.1;
  -(e.ℓ ((fderiv ℝ e.M b.1 a.1) Z +
    e.M b.1 (z.2.2.2-z.1 • fderiv ℝ e.vector b.1 a.1) +
    (a.2.1 • (∑ i : Axis, transverse i b.1.1 (b.2.2 i)) +
      b.2.1 • (∑ i : Axis,
        ((fderiv ℝ (transverse i) b.1.1 a.1.1) (b.2.2 i) +
          transverse i b.1.1 (a.2.2 i)))))) -
    z.1 * fderiv ℝ e.speed b.1 (Z,0)

theorem raw_rate_eval_eq (q : Chart) (e : Eigen) (ε : ℝ) (p : Point)
    (h : q.Valid p) (he : ε ≠ 0) (hb : q.e = e.scaled ε)
    (hR : e.Regular (q.args p)) :
    ε * rawRateNumerator q p = rawRateEval e (rawRateInput q ε p) := by
  rw [raw_rate_unscaled_eigen q e ε p h he hb hR.vector]
  let d := rawFrameData q p
  let a := rawNormalWord q p
  have hm := (hR.matrix_D (q := d) h.ambient a).value
  have hr := (hR.vector_D (q := d) a).value
  change fderiv ℝ e.M (d.U,d.K) (a.U,a.K) = _ at hm
  change fderiv ℝ e.vector (d.U,d.K) (a.U,a.K) = _ at hr
  unfold unscaledRawRate rawRateEval
  dsimp only
  rw [← hm, ← hr]
  change _ = _
  simp only [PressureRows.Frame.change,PressureRows.Frame.div,PressureRows.Frame.DU,
    PressureRows.Frame.D, Finset.sum_add_distrib]
  rfl

theorem raw_rate_eval_smooth (e : Eigen) (z : RawRateInput)
    (hu : z.2.1.1.1 ∈ Ω)
    (hS : ContDiffAt ℝ ∞ e.speed z.2.1.1)
    (hR : ContDiffAt ℝ ∞ e.vector z.2.1.1) :
    ContDiffAt ℝ ∞ (rawRateEval e) z := by
  let b : RawRateInput → RawRateSlice := fun x => x.2.1
  let a : RawRateInput → RawRateSlice := fun x => x.2.2.1
  let ε : RawRateInput → ℝ := fun x => x.1
  let w : RawRateInput → Args := fun x => (b x).1
  let u : RawRateInput → State := fun x => (w x).1
  let d : RawRateInput → Args := fun x => (a x).1
  let k : RawRateInput → State := fun x => x.2.2.2
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hε : ContDiffAt ℝ ∞ ε z := contDiff_fst.contDiffAt
  have hw : ContDiffAt ℝ ∞ w z := hb.fst.contDiffAt
  have hU : ContDiffAt ℝ ∞ u z := hw.fst
  have hd : ContDiffAt ℝ ∞ d z := ha.fst.contDiffAt
  have hk : ContDiffAt ℝ ∞ k z := by unfold k; fun_prop
  have hM : ContDiffAt ℝ ∞ e.M (w z) :=
    (pencil_smooth _ hu _).sub (hS.smul contDiffAt_const)
  have hM' := ((hM.fderiv_right (m := ∞) (by simp)).comp z hw).clm_apply hd
  have hRv := hR.comp z hw
  have hZ := hd.fst.sub (hε.smul hRv)
  have hR' := ((hR.fderiv_right (m := ∞) (by simp)).comp z hw).clm_apply hd
  have hMZ := hM'.clm_apply hZ
  have hMZ' := (hM.comp z hw).clm_apply (hk.sub (hε.smul hR'))
  have hT (i : Axis) : ContDiffAt ℝ ∞ (transverse i) (u z) := symbol_smooth i.succ hu
  have hB (i : Axis) : ContDiffAt ℝ ∞ (fun x => (b x).2.2 i) z := by
    let P : Bundle →L[ℝ] State := ContinuousLinearMap.proj i
    exact P.contDiff.contDiffAt.comp z hb.snd.snd.contDiffAt
  have hA (i : Axis) : ContDiffAt ℝ ∞ (fun x => (a x).2.2 i) z := by
    let P : Bundle →L[ℝ] State := ContinuousLinearMap.proj i
    exact P.contDiff.contDiffAt.comp z ha.snd.snd.contDiffAt
  have hDiv : ContDiffAt ℝ ∞ (fun x => ∑ i : Axis, transverse i (u x) ((b x).2.2 i)) z :=
    ContDiffAt.sum fun i _ => ((hT i).comp z hU).clm_apply (hB i)
  have hDiv' : ContDiffAt ℝ ∞ (fun x => ∑ i : Axis,
      ((fderiv ℝ (transverse i) (u x) (d x).1) ((b x).2.2 i) +
        transverse i (u x) ((a x).2.2 i))) z :=
    ContDiffAt.sum fun i _ =>
      ((((hT i).fderiv_right (m := ∞) (by simp)).comp z hU).clm_apply hd.fst).clm_apply
        (hB i) |>.add (((hT i).comp z hU).clm_apply (hA i))
  have hG := (ha.snd.fst.contDiffAt.smul hDiv).add (hb.snd.fst.contDiffAt.smul hDiv')
  have hL := ((hS.fderiv_right (m := ∞) (by simp)).comp z hw).clm_apply
      (hZ.prodMk (contDiffAt_const (c := (0 : PressureRows.Slopes))))
  exact ((e.ℓ.contDiff.contDiffAt.comp z (hMZ.add hMZ' |>.add hG)).neg).sub (hε.mul hL)

/-- A single Lipschitz constant works on a prescribed compact convex
jet range, including the zero-amplitude face. -/
theorem raw_rate_eval_compact_lipschitz (e : Eigen) {K : Set RawRateInput}
    (hK : IsCompact K) (hc : Convex ℝ K)
    (hu : ∀ z ∈ K, z.2.1.1.1 ∈ Ω)
    (hS : ∀ z ∈ K, ContDiffAt ℝ ∞ e.speed z.2.1.1)
    (hR : ∀ z ∈ K, ContDiffAt ℝ ∞ e.vector z.2.1.1) :
    ∃ L ≥ (0:ℝ), ∀ x ∈ K, ∀ y ∈ K,
      |rawRateEval e y - rawRateEval e x| ≤ L * ‖y-x‖ := by
  let f := rawRateEval e
  have h (z : RawRateInput) (hz : z ∈ K) : ContDiffAt ℝ ∞ f z :=
    raw_rate_eval_smooth e z (hu z hz) (hS z hz) (hR z hz)
  have hcont : ContinuousOn (fun z => ‖fderiv ℝ f z‖) K := fun z hz =>
    ((h z hz).fderiv_right (m := ∞) (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨L,hL⟩ := (hK.image_of_continuousOn hcont).bddAbove
  refine ⟨max 0 L,le_max_left _ _,fun x hx y hy => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h z hz).differentiableAt (by simp))
    (fun z hz => (hL ⟨z,hz,rfl⟩).trans (le_max_right _ _)) hx hy

/-- Restore the single explicit inverse amplitude only after
comparing the two normalized raw values on the common compact range. -/
theorem raw_rate_from_jet_drift (q : Chart) (e : Eigen) (p p₀ : Point) (ε L : ℝ)
    (hp : q.Valid p) (hp₀ : q.Valid p₀) (he : 0 < ε)
    (hb : q.e = e.scaled ε) (hr : e.Regular (q.args p)) (hr₀ : e.Regular (q.args p₀))
    (hLip : |rawRateEval e (rawRateInput q ε p) -
      rawRateEval e (rawRateInput q ε p₀)| ≤ L * ‖rawRateInput q ε p-rawRateInput q ε p₀‖) :
    |rawRateNumerator q p-rawRateNumerator q p₀| ≤
      L * ‖rawRateInput q ε p-rawRateInput q ε p₀‖ / ε := by
  have hh : ε*(rawRateNumerator q p-rawRateNumerator q p₀) =
      rawRateEval e (rawRateInput q ε p) - rawRateEval e (rawRateInput q ε p₀) := by
    rw [mul_sub,raw_rate_eval_eq q e ε p hp he.ne' hb hr,
      raw_rate_eval_eq q e ε p₀ hp₀ he.ne' hb hr₀]
  rw [← hh,abs_mul,abs_of_pos he] at hLip
  exact (le_div_iff₀ he).mpr (by simpa only [mul_comm] using hLip)

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_rate_eval_eq
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_rate_eval_compact_lipschitz

#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_rate_from_jet_drift
