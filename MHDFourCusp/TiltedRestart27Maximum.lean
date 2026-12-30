import MHDFourCusp.TiltedRestart27GradientMove

/-!
# Realizing the moving physical center after regularization

The supremum is taken over a fixed physical interval, common to the
approximations and to their limit. Convergence of the full gradient at
its moving evaluation point prevents a spurious maximum from disappearing
in the limit. The two constants in the gradient estimate are unchanged.
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8400
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology
open FullAtlas (event)
open FullCover (Angles)
open PressureWord (Point jet)
open PressureRows (db D)
open scoped ContDiff

theorem maximum_transfer {H w t a x ε l L V : ℝ} {T X : ℕ → ℝ} {z : Angles}
    {f : ℕ → Point → State} {v : Point → State} {e : State →L[ℝ] ℝ}
    (hH : 0 ≤ H) (hw : 0 < w) (hT : Tendsto T along (𝓝 a)) (hX : Tendsto X along (𝓝 x))
    (fixed : ∀ y, |y-x| ≤ w/64 →
      Tendsto (fun i => fderiv ℝ (f i) (event t y z)) along (𝓝 (fderiv ℝ v (event t y z))))
    (paid : ∀ᶠ i in along, ∀ y, |y-X i| < w → let p := event t y z
      ContDiffAt ℝ ∞ (f i) p ∧ ∀ α : PressureWord.Word, α.length = 2 → ‖jet α (f i) p‖ ≤ H)
    (M : ℕ → ℝ)
    (good : ∀ᶠ i in along, |M i-X i| ≤ V*(T i-t) ∧ |M i-X i| < w/256 ∧
      ∀ y, |y-X i| < w/8 →
        let P := fun s => D db (f i) (event t s z)
        let cost := ε*(T i-t)+|y-M i|^((2:ℝ)/3)
        e (P y) ≤ e (P (M i)) ∧ l*ε ≤ cost*‖P y‖ ∧ cost*‖P y‖ ≤ L*ε) :
    let m := limUnder along M
    let P := fun s => D db v (event t s z)
    Tendsto M along (𝓝 m) ∧
    Tendsto (fun i => fderiv ℝ (f i) (event t (M i) z)) along (𝓝 (fderiv ℝ v (event t m z))) ∧
    |m-x| ≤ V*(a-t) ∧ |m-x| ≤ w/256 ∧
    ∀ y, |y-x| ≤ w/64 →
      let cost := ε*(a-t)+|y-m|^((2:ℝ)/3)
      e (P y) ≤ e (P m) ∧ l*ε ≤ cost*‖P y‖ ∧ cost*‖P y‖ ≤ L*ε := by
  intro m P
  have near (y) (hy : |y-x| ≤ w/64) : ∀ᶠ i in along, |y-X i| < w/8 :=
    (hX.const_sub y).abs.eventually (gt_mem_nhds (by linarith only [hy,hw]))
  have small : ∀ᶠ i in along, |x-X i| < w/8 :=
    near x (by rw [sub_self,abs_zero]; positivity)
  have lim : Tendsto M along (𝓝 m) := by
    apply (chosen (fun i (_ : ℝ) => M i) (0:ℝ) (isCompact_closedBall x w) _).2
    filter_upwards [good,small] with i hi hs
    change M i ∈ Metric.closedBall x w
    rw [Metric.mem_closedBall,Real.dist_eq]
    rw [abs_sub_comm] at hs
    linarith only [hi.2.1,hs,hw,abs_sub_le (M i) (X i) x]
  have speed := le_of_tendsto_of_tendsto ((lim.sub hX).abs)
    ((hT.sub_const t).const_mul V) (good.mono (fun i hi => hi.1))
  have rad : |m-x| ≤ w/256 :=
    le_of_tendsto ((lim.sub hX).abs) (good.mono fun i hi => hi.2.1.le)
  have inCore : |m-x| ≤ w/64 := by linarith only [rad,hw]
  have motion := column_derivative_move (Y := M) (X := X) (w := w) hH lim
    (fixed m inCore) (by
      filter_upwards [good,near m inCore,paid] with i hi hm ok
      exact ⟨by linarith only [hi.2.1,hw],by linarith only [hm,hw],ok⟩)
  refine ⟨lim,motion,speed,rad,?_⟩
  intro y hy cost
  have projection : Tendsto (fun i => e (D db (f i) (event t (M i) z))) along (𝓝 (e (P m))) :=
    e.continuous.continuousAt.tendsto.comp
      (((ContinuousLinearMap.apply ℝ State db).continuous.tendsto _).comp motion)
  have dx : Tendsto (fun i => D db (f i) (event t y z)) along (𝓝 (P y)) :=
    ((ContinuousLinearMap.apply ℝ State db).continuous.tendsto _).comp (fixed y hy)
  have weight : Tendsto (fun i => ε*(T i-t)+|y-M i|^((2:ℝ)/3)) along (𝓝 cost) :=
    ((hT.sub_const t).const_mul ε).add ((lim.const_sub y).abs.rpow_const
      (Or.inr (by norm_num : (0:ℝ) ≤ 2/3)))
  have region := (good.and (near y hy)).mono fun i hi => hi.1.2.2 y hi.2
  exact ⟨le_of_tendsto_of_tendsto ((e.continuous.tendsto _).comp dx) projection
      (region.mono fun i hi => hi.1),
    ge_of_tendsto (weight.mul dx.norm) (region.mono fun i hi => hi.2.1),
    le_of_tendsto (weight.mul dx.norm) (region.mono fun i hi => hi.2.2)⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.maximum_transfer
