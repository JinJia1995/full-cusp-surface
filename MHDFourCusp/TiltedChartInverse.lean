import MHDFourCusp.TiltedChartLift
import MHDFourCusp.TiltedChartCover

/-!
# Uniform bounds for the inverse tilted clock

Normalize the centre before taking derivatives: the two inverse maps
then agree as functions, not just at a particular physical point.
Smoothness on a compact parameter box bounds the spatial and time
derivatives uniformly, even at zero tilt.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set
open FullCover (Angles Slope qCos vSin rate)
open FullSine (X)
open History (speed)
open Divergence (dt)
open scoped ContDiff

def unwind (κ : ℝ) (p : Slope) (z : Angles) (v : X) : Point :=
  atLabel (v.1 / speed κ p (v.2.1-z)) (Fin.cases v.2.2 v.2.1)

private abbrev Params := ℝ × Slope × Angles

private def family (u : Params) := unwind u.1 u.2.1 u.2.2

/-- Work on a closed product of parameters, not only the cone of allowed slopes. -/
private theorem speed_pos {κ : ℝ} {p : Slope} (hk : κ ≤ 1/12)
    (hp : ‖p‖ ≤ 1/12) (y : Angles) : 0 < speed κ p y := by
  have h := (FullCover.torus_rate (by norm_num : (0:ℝ) < 1/12) le_rfl hp y).1
  apply lt_of_lt_of_le ((by norm_num : (0:ℝ) < 1/2).trans_le h)
  unfold speed rate qCos
  exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_right (neg_le_neg hk)
    (add_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sub_nonneg.mpr (Real.cos_le_one _)))) _) _

private theorem speed_smooth : ContDiff ℝ ∞ (fun w : Params × X =>
    speed w.1.1 w.1.2.1 (w.2.2.1-w.1.2.2)) := by
  have angle (j : Fin 2) : ContDiff ℝ ∞ (fun w : Params × X => w.2.2.1 j - w.1.2.2 j) :=
    ((contDiff_apply ℝ ℝ j).comp contDiff_snd.snd.fst).sub
      ((contDiff_apply ℝ ℝ j).comp contDiff_fst.snd.snd)
  have slope (j : Fin 2) : ContDiff ℝ ∞ (fun w : Params × X => w.1.2.1 j) :=
    (EuclideanSpace.proj j : Slope →L[ℝ] ℝ).contDiff.comp contDiff_fst.snd.fst
  simp only [speed,rate,qCos,FullCover.dot,FullCover.vSin_apply,Pi.sub_apply]
  exact (contDiff_const.add (contDiff_fst.fst.neg.mul
    ((contDiff_const.sub (angle 0).cos).add (contDiff_const.sub (angle 1).cos)))).add
    (((slope 0).mul (angle 0).sin).add ((slope 1).mul (angle 1).sin))

private theorem joint_smooth (w : Params × X) (hk : w.1.1 ≤ 1/12)
    (hp : ‖w.1.2.1‖ ≤ 1/12) : ContDiffAt ℝ ∞ (Function.uncurry family) w := by
  have labels : ContDiff ℝ ∞ (fun u : Params × X =>
      (Fin.cases u.2.2.2 u.2.2.1 : Strip.Point 2)) := by
    apply contDiff_pi.mpr
    intro j
    cases j using Fin.cases with
    | zero => exact contDiff_snd.snd.snd
    | succ j => exact (contDiff_apply ℝ ℝ j).comp contDiff_snd.snd.fst
  have time : ContDiffAt ℝ ∞ (fun u : Params × X =>
      u.2.1 / speed u.1.1 u.1.2.1 (u.2.2.1-u.1.2.2)) w :=
    contDiffAt_snd.fst.div speed_smooth.contDiffAt (speed_pos hk hp _).ne'
  exact (time.smul (contDiffAt_const (c := dt))).add
    ((Cartesian.spatial 2).contDiff.comp labels).contDiffAt

theorem unwind_smooth {κ : ℝ} {p : Slope} (hκ : κ ≤ 1/12) (hp : ‖p‖ ≤ κ)
    (z : Angles) : ContDiff ℝ ∞ (unwind κ p z) := by
  refine contDiff_iff_contDiffAt.mpr fun v => ?_
  exact (joint_smooth ((κ,p,z),v) hκ (hp.trans hκ)).comp v
    ((contDiffAt_const (c := (κ,p,z))).prodMk contDiffAt_id)

/-- Differentiate in the second argument only, while retaining continuity
of the resulting operator norm in both arguments. -/
private theorem partial_norm {A E H : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : A → E → H} {w : A × E} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) w) (n : ℕ) :
    ContinuousAt (fun x : A × E => ‖iteratedFDeriv ℝ n (f x.1) x.2‖) w := by
  induction n generalizing H with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact hf.continuousAt.norm
  | succ n ih =>
    have hd : ContDiffAt ℝ ∞ (Function.uncurry (fun a => fderiv ℝ (f a))) w := by
      refine ContDiffAt.fderiv (f := fun x : A × E => f x.1) (g := Prod.snd)
        (n := ∞) ?_ contDiffAt_snd (by simp)
      exact hf.comp (w,w.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    simpa only [norm_iteratedFDeriv_fderiv] using ih hd

private def anglesBox : Set Angles := Icc 0 (fun _ => 2*Real.pi)

private theorem normalize_center (z : Angles) :
    ∃ c ∈ anglesBox, ∀ κ p, unwind κ p z = unwind κ p c := by
  have per : Function.Periodic (fun t : ℝ => (Real.sin t,Real.cos t)) (2*Real.pi) :=
    fun t => Prod.ext (Real.sin_add_two_pi t) (Real.cos_add_two_pi t)
  choose c hc he using fun j => per.exists_mem_Ico₀ (by positivity) (z j)
  refine ⟨c,⟨fun j => (hc j).1,fun j => (hc j).2.le⟩,?_⟩
  have hs (j) : Real.sin (z j) = Real.sin (c j) := congrArg Prod.fst (he j)
  have hcos (j) : Real.cos (z j) = Real.cos (c j) := congrArg Prod.snd (he j)
  intro κ p
  funext v
  simp only [unwind,speed,rate,qCos,FullCover.dot,FullCover.vSin_apply,Pi.sub_apply,
    Real.sin_sub,Real.cos_sub,hs,hcos]

/-- One constant works for every centre, slope and observation in the
physical box. We include order zero and the closed parameter value κ = 0. -/
theorem unwind_cell_bounds_order (A B : ℝ) (N : ℕ) :
    ∃ C > (0:ℝ), ∀ {κ : ℝ} {p : Slope} (z : Angles) (v : X),
      κ ≤ 1/12 → ‖p‖ ≤ κ → |v.1| ≤ 4 → v.2.1 ∈ Icc 0 (fun _ => 2*Real.pi) →
      v.2.2 ∈ Icc A B → ContDiffAt ℝ ∞ (unwind κ p z) v ∧
        ∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n (unwind κ p z) v‖ ≤ C := by
  let K : Set (Params × X) :=
    (Icc 0 (1/12) ×ˢ (Metric.closedBall 0 (1/12) ×ˢ anglesBox)) ×ˢ
      (Icc (-4) 4 ×ˢ (anglesBox ×ˢ Icc A B))
  have ha : IsCompact anglesBox := isCompact_Icc
  have hk : IsCompact K :=
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod ha)).prod
      (isCompact_Icc.prod (ha.prod isCompact_Icc))
  let cost := fun w : Params × X =>
    ∑ n ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ n (family w.1) w.2‖
  have cont : ContinuousOn cost K := by
    refine continuousOn_finset_sum _ fun n _ w hw => ?_
    have hp : ‖w.1.2.1‖ ≤ 1/12 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1.2.1
    exact (partial_norm (joint_smooth w hw.1.1.2 hp) n).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn cont
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro κ p z v hκ hp ht hy hl
  refine ⟨(unwind_smooth hκ hp z).contDiffAt,?_⟩
  obtain ⟨c,hc,eq⟩ := normalize_center z
  have hw : ((κ,p,c),v) ∈ K :=
    ⟨⟨⟨(norm_nonneg p).trans hp,hκ⟩,⟨by simpa using hp.trans hκ,hc⟩⟩,
     ⟨abs_le.mp ht,hy,hl⟩⟩
  intro n hn
  rw [eq κ p]
  have bound : ‖iteratedFDeriv ℝ n (unwind κ p c) v‖ ≤ cost ((κ,p,c),v) :=
    Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (unwind κ p c) v‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact bound.trans ((le_abs_self _).trans ((hC _ hw).trans (le_max_right _ _)))

theorem unwind_cell_bounds (A B : ℝ) :
    ∃ C > (0:ℝ), ∀ {κ : ℝ} {p : Slope} (z : Angles) (v : X),
      κ ≤ 1/12 → ‖p‖ ≤ κ → |v.1| ≤ 4 → v.2.1 ∈ Icc 0 (fun _ => 2*Real.pi) →
      v.2.2 ∈ Icc A B → ContDiffAt ℝ ∞ (unwind κ p z) v ∧
        ∀ n : ℕ, n ≤ 4 → ‖iteratedFDeriv ℝ n (unwind κ p z) v‖ ≤ C :=
  unwind_cell_bounds_order A B 4

theorem unwind_bounds :
    ∃ C > (0:ℝ), ∀ {κ : ℝ} {p : Slope} (z : Angles) (v : X),
      κ ≤ 1/12 → ‖p‖ ≤ κ → |v.1| ≤ 4 → v.2.1 ∈ Icc 0 (fun _ => 2*Real.pi) →
      |v.2.2| ≤ 1 → ContDiffAt ℝ ∞ (unwind κ p z) v ∧
        ∀ n : ℕ, n ≤ 4 → ‖iteratedFDeriv ℝ n (unwind κ p z) v‖ ≤ C := by
  obtain ⟨C,hC,bound⟩ := unwind_cell_bounds (-1) 1
  exact ⟨C,hC,fun z v hκ hp ht hy hl => bound z v hκ hp ht hy (abs_le.mp hl)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
