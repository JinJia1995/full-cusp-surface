import MHDFourCusp.TiltedChartWallSection

/-!
# A uniform positive clock step and actual pressure roots

This is the numerical part *after* attaching a physical layer. Smoothness
is pointwise; the uniform estimate involves only first and second words.
There is no common modulus of continuity hypothesis for the family of cuts.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology FullAtlas
open PressureRows (Chart Eigen D HasD jetAt pressureX pressureY input forward)
open Divergence (Point Field dt dx)
open scoped ContDiff

variable {q : Chart} {u : Field} {ℓ : Row} {e : Eigen} {y : Y 2}
    {t x a b c l r W κ ε d M h k δ : ℝ}

def tolerance (ε κ : ℝ) : ℝ := min (ε^20/8) (min (1/8) (κ/8))

/-- A common clock step even when the clock speed depends on the angle. -/
def advanceStep (ℓ : Row) (ε κ M d : ℝ) : ℝ :=
  min d (tolerance ε κ / (1+(1+‖ℓ‖)*M)) / 2

theorem advanceStep_pos (ℓ : Row) (he : 0 < ε) (hκ : 0 < κ) (hM : 0 ≤ M)
    (hd : 0 < d) : 0 < advanceStep ℓ ε κ M d := by
  unfold advanceStep tolerance
  positivity

theorem step_budget (hM : 0 ≤ M) (hk : 0 < k) (hk' : k ≤ 3/2)
    (hh : h ∈ Ioc 0 (advanceStep ℓ ε κ M d)) :
    h*k ∈ Icc 0 d ∧ M*(h*k) ≤ tolerance ε κ ∧ ‖ℓ‖*(M*(h*k)) ≤ tolerance ε κ := by
  have hp := mul_pos hh.1 hk
  have hu : h*k ≤ min d (tolerance ε κ / (1+(1+‖ℓ‖)*M)) := by
    have h₁ := hh.2
    unfold advanceStep at h₁
    linarith only [hh.1,h₁,mul_le_mul_of_nonneg_left hk' hh.1.le]
  obtain ⟨hd,he⟩ := le_min_iff.mp hu
  have hc := (le_div_iff₀ (by positivity : 0 < 1+(1+‖ℓ‖)*M)).mp he
  have hm := mul_nonneg hM hp.le
  exact ⟨⟨hp.le,hd⟩,by linarith only [hc,hp,mul_nonneg (norm_nonneg ℓ) hm],
    by linarith only [hc,hm,hp]⟩

private theorem time_drift {f : Field} (hδ : δ ∈ Icc 0 d)
    (bounds : ∀ s ∈ Icc t (t+d), DifferentiableAt ℝ f (event s x y) ∧
      ‖D dt f (event s x y)‖ ≤ M) :
    ‖f (event (t+δ) x y) - f (event t x y)‖ ≤ M*δ := by
  let F := fun s => f (event s x y)
  have line (s : ℝ) : HasDerivAt (fun z => event z x y) dt s := by
    simpa only [event,one_smul,dt] using
      ((((hasDerivAt_id' s).smul_const dt).add_const (x • (Cartesian.e (some 0) : Point))).add_const
        (liftY y))
  have diff (s : ℝ) (hs : s ∈ Icc t (t+d)) :
      HasDerivAt F (D dt f (event s x y)) s :=
    (bounds s hs).1.hasFDerivAt.comp_hasDerivAt s (line s)
  have ht : t ∈ Icc t (t+d) := ⟨le_rfl,le_add_of_nonneg_right (hδ.1.trans hδ.2)⟩
  have ht' : t+δ ∈ Icc t (t+d) := ⟨le_add_of_nonneg_right hδ.1,by linarith only [hδ.2]⟩
  have est := (convex_Icc (𝕜 := ℝ) t (t+d)).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (diff s hs).differentiableAt)
    (fun s hs => by rw [(diff s hs).deriv]; exact (bounds s hs).2) ht ht'
  simpa only [F,add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg hδ.1] using est

/-- A pointwise budget on the genuine attached layer, before taking any
pressure derivative or normal inverse. -/
def Layer (u : Field) (y : Y 2) (t d L U M : ℝ) : Prop :=
  ∀ s ∈ Icc t (t+d), ∀ x ∈ Icc L U, ContDiffAt ℝ ∞ u (event s x y) ∧
    ∀ β : PressureWord.Word, 0 < β.length → β.length ≤ 2 →
      ‖PressureWord.jet β u (event s x y)‖ ≤ M

theorem Layer.drift {L U : ℝ} (layer : Layer u y t d L U M)
    (hδ : δ ∈ Icc 0 d) (hx : x ∈ Icc L U) :
    ‖u (event (t+δ) x y)-u (event t x y)‖ ≤ M*δ ∧
    ∀ j, ‖D (dx j) u (event (t+δ) x y)-D (dx j) u (event t x y)‖ ≤ M*δ := by
  refine ⟨time_drift hδ ?_,fun j => time_drift hδ ?_⟩
  · intro s hs
    obtain ⟨smooth,words⟩ := layer s hs x hx
    exact ⟨smooth.differentiableAt (by simp),words [none] (by decide) (by decide)⟩
  · intro s hs
    obtain ⟨smooth,words⟩ := layer s hs x hx
    exact ⟨(HasD.mixed (smooth.of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)) dt (dx j)).diff,
      words [some j, none] (by simp) (by simp)⟩

private theorem spectral_stability {v w : PressureRows.CartesianJet} (hκ : 0 < κ)
    (normal : 1/2 ≤ pressureX ℓ v) (state : dist v.1 rest ≤ κ)
    (ratio : ‖pressureY ℓ v‖ ≤ κ*pressureX ℓ v)
    (u' : ‖w.1-v.1‖ ≤ κ/8) (x' : |pressureX ℓ w-pressureX ℓ v| ≤ 1/8)
    (y' : ‖pressureY ℓ w-pressureY ℓ v‖ ≤ κ/8) :
    dist (input ℓ w) (rest,0) < 2*κ := by
  have hn := (abs_le.mp x').1
  have hp : 3/8 ≤ pressureX ℓ w := by linarith only [normal,hn]
  suffices h : w ∈ PressureRows.admissible ℓ rest (2*κ) from
    ((PressureRows.admissible_iff (by positivity : 0 < 2*κ)).mp h).2
  refine ⟨by linarith only [hp],?_,?_⟩
  · rw [← dist_eq_norm] at u'
    exact (dist_triangle _ v.1 _).trans_lt (by linarith only [u',state,hκ])
  · have ht := norm_add_le (pressureY ℓ w-pressureY ℓ v) (pressureY ℓ v)
    rw [sub_add_cancel] at ht
    linarith only [ht,y',ratio,hκ,mul_le_mul_of_nonneg_left hn hκ.le,
      mul_le_mul_of_nonneg_left hp hκ.le]

structure Reopened (e : Eigen) (u : Field) (t : ℝ) (y : Y 2)
    (a b c l r κ ε : ℝ) : Prop where
  margin : Margin (fun x => e.ℓ (u (event t x y)))
    (fun x => pressureX e.ℓ (jetAt u (event t x y)))
    (l-ε^20) (r+ε^20) (a+c) (b+c) (1/4) (ε^20/8)
  smooth : ∀ x ∈ Icc (l-ε^20) (r+ε^20), ContDiffAt ℝ ∞ u (event t x y)
  room : ∀ x ∈ Icc (l-ε^20) (r+ε^20),
    dist (input e.ℓ (jetAt u (event t x y))) (rest,0) < 2*κ

theorem FixedSection.advance (cut : FixedSection q u t y a b c l r W κ ε)
    (hκ : 0 < κ) (hM : 0 ≤ M) (hk : 0 < k) (hk' : k ≤ 3/2)
    (layer : Layer u y t d (l-ε^20) (r+ε^20) M)
    (hh : h ∈ Ioc 0 (advanceStep q.e.ℓ ε κ M d)) :
    Reopened q.e u (t+h*k) y a b c l r κ ε := by
  obtain ⟨hδ,hstate,hrow⟩ := step_budget hM hk hk' hh
  have ht : t+h*k ∈ Icc t (t+d) :=
    ⟨le_add_of_nonneg_right hδ.1,by linarith only [hδ.2]⟩
  have smooth := fun x hx => (layer _ ht x hx).1
  have pBound {v w : State} (hvw : ‖v-w‖ ≤ M*(h*k)) :
      |q.e.ℓ v-q.e.ℓ w| ≤ tolerance ε κ := by
    rw [← map_sub,← Real.norm_eq_abs]
    exact (q.e.ℓ.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hvw (norm_nonneg _)).trans hrow)
  have p (x : ℝ) (hx : x ∈ Icc (l-ε^20) (r+ε^20)) :
      |q.e.ℓ (u (event (t+h*k) x y))-q.e.ℓ (u (event t x y))| ≤ ε^20/8 :=
    (pBound (layer.drift hδ hx).1).trans (min_le_left _ _)
  have xBound (x : ℝ) (hx : x ∈ Icc (l-ε^20) (r+ε^20)) :
      |pressureX q.e.ℓ (jetAt u (event (t+h*k) x y))-
        pressureX q.e.ℓ (jetAt u (event t x y))| ≤ 1/8 :=
    (pBound ((layer.drift hδ hx).2 0)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have small : tolerance ε κ ≤ κ/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨?_,smooth,?_⟩
  · have diff (x : ℝ) (hx : x ∈ Icc (l-ε^20) (r+ε^20)) :
        HasDerivAt (fun w => q.e.ℓ (u (event (t+h*k) w y)))
          (pressureX q.e.ℓ (jetAt u (event (t+h*k) x y))) x := by
      have line := ray_deriv (event (t+h*k) 0 y) x
      rw [ray_event] at line
      exact q.e.ℓ.hasFDerivAt.comp_hasDerivAt x
        (((smooth x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x line)
    have hl := p _ (left_mem_Icc.mpr cut.margin.width.le)
    have hr := p _ (right_mem_Icc.mpr cut.margin.width.le)
    convert cut.margin.perturb diff (hl.trans (by linarith only []))
      (hr.trans (by linarith only []))
      (fun x hx => (xBound x hx).trans (by norm_num)) using 1 <;> ring
  · intro x hx
    obtain ⟨hx₁,hx₂,hx₃⟩ := cut.spectral x hx
    obtain ⟨hs,hj⟩ := layer.drift hδ hx
    refine spectral_stability (v := jetAt u (event t x y)) hκ hx₁ hx₂ hx₃
      (hs.trans (hstate.trans small)) (xBound x hx) ?_
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      rw [Real.norm_eq_abs]
      exact (pBound (hj j.succ)).trans small

theorem Reopened.roots (new : Reopened e u t y a b c l r κ ε)
    (he : 0 < ε) {v : ℝ} (hv : v ∈ Icc a b) :
    ∃! x, x ∈ Ioo (l-ε^20) (r+ε^20) ∧ e.ℓ (u (event t x y)) = v+c :=
  new.margin.unique (by norm_num) (by positivity)
    (v := v+c) ⟨by linarith only [hv.1],by linarith only [hv.2]⟩

/-- A real pressure inverse on the enlarged time section, with a smooth
Cartesian inverse germ anchored precisely at its unique physical root. -/
theorem Reopened.inverse (new : Reopened e u t y a b c l r κ ε)
    (he : 0 < ε) {v : ℝ} (hv : v ∈ Icc a b) :
    ∃! x, x ∈ Ioo (l-ε^20) (r+ε^20) ∧ e.ℓ (u (event t x y)) = v+c ∧
      ∃ Φ, (Chart.mk u Φ e).InverseAt c (event t x y) ∧
        ContDiffAt ℝ ∞ Φ (event t v y) ∧ (Chart.mk u Φ e).graph (event t v y) = event t x y := by
  obtain ⟨x,⟨hx,hval⟩,uniq⟩ := new.roots he hv
  refine ⟨x,⟨hx,hval,?_⟩,fun z hz => uniq z ⟨hz.1,hz.2.1⟩⟩
  have hpos : 0 < pressureX e.ℓ (jetAt u (event t x y)) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (new.margin.slope x (Ioo_subset_Icc_self hx))
  have hz : forward u e.ℓ c (event t x y) = event t v y := by
    rw [forward,hval,add_sub_cancel_right,PressureRows.label,long_event]
    change event t x y + (v-x) • Cartesian.e (some 0) = event t v y
    rw [event,event,add_right_comm]
    congr 1
    rw [add_assoc,← add_smul,add_sub_cancel]
  obtain ⟨Φ,hΦ,hs⟩ := Chart.inverse_of_smooth e c
    (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    (new.smooth x (Ioo_subset_Icc_self hx)) hpos.ne'
  have center : (Chart.mk u Φ e).graph (forward u e.ℓ c (event t x y)) = event t x y :=
    hΦ.center
  rw [hz] at hs center
  exact ⟨Φ,hΦ,hs,center⟩

end MHDFourCusp.MHD.GraphVector.FixedWall
end

#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.advanceStep_pos
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.FixedSection.advance
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.Reopened.inverse
