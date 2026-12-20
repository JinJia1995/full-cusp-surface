import FullCuspData

/-!
# A common support and a common threshold for all the clocks
-/
namespace Cusp.FullClock
open Cartesian Set Strip StripNorm FullCurrent MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology Real
noncomputable section

/-- The length of the cutoff is fixed independently of the data and of
the compact set returned by the first-contact theorem. -/
structure Window (b L Tcap center radius : ℝ) where
  χ : ℝ → ℝ
  R : ℝ
  pos : 0 < R
  left : 0-R ≤ center-radius
  right : center+radius ≤ 0+R
  smooth : ContDiff ℝ ∞ χ
  near : ∀ x : Space 2, |longitudinal 2 x| ≤ L → time 2 x ∈ Icc 0 Tcap →
    ∀ j, χ (longitudinal 2 x - time 2 x * speed b j) = 1
  small : ∀ x, |χ x| ≤ 1
  far : ∀ x, R ≤ |x| → χ x = 0

theorem window (b L Tcap center radius : ℝ) :
    Nonempty (Window b L Tcap center radius) := by
  let r := |center| + |radius| + |L| + |Tcap| *(|b|+2) + 1
  have hr : 0 < r := by unfold r; positivity
  let χ : ContDiffBump (0:ℝ) := ⟨r,r+1,hr,by linarith⟩
  refine ⟨⟨χ,r+1,by positivity,?_,?_,χ.contDiff,?_,?_,?_⟩⟩
  · unfold r
    linarith [neg_le_abs center,le_abs_self radius,abs_nonneg L,
      show 0 ≤ |Tcap| *(|b|+2) by positivity]
  · unfold r
    linarith [le_abs_self center,le_abs_self radius,abs_nonneg L,
      show 0 ≤ |Tcap| *(|b|+2) by positivity]
  · intro x hx ht j
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    change _ ≤ r
    have hv : |speed b j| ≤ |b| + 2 := by
      rcases j with _|⟨_|_,i⟩ <;> simp only [speed] <;>
        refine (abs_add_le _ _).trans ?_ <;> norm_num
    have ha : |time 2 x| ≤ |Tcap| := (abs_of_nonneg ht.1).le.trans (ht.2.trans (le_abs_self _))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    unfold r
    linarith [abs_nonneg center,abs_nonneg radius,le_abs_self L,
      mul_le_mul ha hv (abs_nonneg _) (abs_nonneg _)]
  · intro x
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  · intro x hx
    exact χ.zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs];exact hx)

namespace Window
variable {b L Tcap center radius : ℝ} (w : Window b L Tcap center radius)
variable {κ : ℝ} {p : FullCover.Slope}

theorem bound_initial (hp : ‖p‖ ≤ κ) (z : Plane) (x : Space 2) :
    ‖data w.χ (modes (coeff κ p z)) x‖ ≤ 3*((10+4*w.R)*κ) := by
  have hk : 0 ≤ κ := (norm_nonneg _).trans hp
  have hr := w.pos
  let B := (10+4*w.R)*κ
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨hd,hk'⟩ := modes_bounds hp z (transverse x)
  have aux (j : Channel) : ‖data w.χ (modes (coeff κ p z)) x j‖ ≤ B := by
    rw [Real.norm_eq_abs]
    rcases j with _|⟨j,i⟩
    · change |w.χ (longitudinal 2 x)*modes (coeff κ p z) (transverse x)| ≤ B
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (w.small _)).trans (hd.trans ?_)
      unfold B
      nlinarith
    · change |w.χ (longitudinal 2 x)*longitudinal 2 x*
        fderiv ℝ (modes (coeff κ p z)) (transverse x) (Pi.single i 1)| ≤ B
      by_cases hout : w.R ≤ |longitudinal 2 x|
      · rw [w.far _ hout,zero_mul,zero_mul,abs_zero]
        exact hB
      rw [abs_mul,abs_mul]
      refine (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (w.small _)).trans
        (not_le.mp hout).le) (hk' i) (abs_nonneg _) hr.le).trans ?_
      unfold B
      nlinarith
  have sq : ‖data w.χ (modes (coeff κ p z)) x‖^2 ≤ ∑ _ : Channel, B^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (aux j) _
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Channel = 5 by decide,nsmul_eq_mul] at sq
  norm_num at sq
  change _ ≤ 3*B
  nlinarith

theorem uniformly_small (N : ℕ) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ δ > (0:ℝ), δ ≤ 1/12 ∧ ∀ κ, κ ≤ δ → ∀ p : FullCover.Slope, ‖p‖ ≤ κ →
    ∀ z : Plane, let d := modes (coeff κ p z)
    WeakPerturbation N per 0 w.R (jets w.χ d) ∧
    FullShear.Aug.size N per 0 w.R (jets w.χ d) < η ∧
    (∀ x, ‖data w.χ d x‖ ≤ ρ/3) ∧ (∀ x, 0 < lapse d x) := by
  obtain ⟨a,ha,hs⟩ := small_jets w.smooth N w.R hη
  have hr := w.pos
  refine ⟨min (min a (1/12)) (ρ/(9*(10+4*w.R))),by positivity,
    (min_le_left _ _).trans (min_le_right _ _),?_⟩
  intro κ hκ p hp z d
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hκ
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  refine ⟨weak w.smooth w.far (modes_contDiff _) (modes_periodic _) N,
    hs κ h₃ p hp z,fun x => (w.bound_initial hp z x).trans ?_,?_⟩
  · linarith [(le_div_iff₀ (by positivity : 0 < 9*(10+4*w.R))).mp h₂]
  · intro x
    unfold lapse d
    linarith [(abs_le.mp (modes_bounds hp z (transverse x)).1).1]

end Window
end
end Cusp.FullClock

#print axioms Cusp.FullClock.Window.uniformly_small
#print axioms Cusp.FullClock.readout
