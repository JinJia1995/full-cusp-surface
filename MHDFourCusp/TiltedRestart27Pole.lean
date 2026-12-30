import MHDFourCusp.TiltedRestart27Roots
import MHDFourCusp.TiltedChartResidue

/-!
# A lower bound for the physical compression on the limiting vertical

The comparison is valid at any physical x in the common cylinder.
It permits the measured impact abscissa to change with the smoothing.
The projected physical gradient is exactly the inverse spacing.
-/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label D db)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)
open scoped ContDiff

def poleCost (c C L ε τ x : ℝ) :=
  C * (ε * τ + ((|x| + L * τ) / (c/3)) ^ ((2:ℝ)/3))

theorem poleCost_continuous (c C L ε : ℝ) :
    Continuous (fun p : ℝ × ℝ => poleCost c C L ε p.1 p.2) := by
  unfold poleCost
  fun_prop (disch := norm_num)

@[simp] theorem poleCost_zero (c C L ε : ℝ) : poleCost c C L ε 0 0 = 0 := by
  simp [poleCost,Real.zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0)]

theorem spacing_le_cost {J c C L ε τ a X x y : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (upper : J ≤ C * (ε * τ + a^2)) (root : c/3*|a|^3 ≤ |x-X|)
    (drift : |X-y| ≤ L*τ) : J ≤ poleCost c C L ε τ (x-y) := by
  refine upper.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC.le)
  have fee : |a|^3 ≤ (|x-y|+L*τ)/(c/3) := by
    rw [le_div_iff₀' (by positivity : 0 < c/3)]
    apply root.trans
    apply (abs_sub_le x y X).trans
    rw [abs_sub_comm y X]
    exact add_le_add le_rfl drift
  have hh := Real.rpow_le_rpow (by positivity) fee (by norm_num : (0:ℝ) ≤ 2/3)
  rw [← Real.rpow_natCast_mul (abs_nonneg a),
    show ((3:ℕ) : ℝ)*((2:ℝ)/3) = ((2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,sq_abs] at hh
  exact hh

theorem Budget.core_pole (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ L > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z, ∀ t ∈ Ico t₀ (t₀+T z), ∀ x, |x-label (Y z)| < coreWidth i k w.Δ*ε^6 →
        1 ≤ poleCost (tubeLow i k) (tubeHigh i w) L ε (t₀+T z-t) (x-label (Y z)) *
          ((fixedEigen i).scaled ε).ℓ (D db u.sol (event t x z)) := by
  obtain ⟨L,hL,anchor⟩ := w.anchor_lipschitz i M
  refine ⟨L,hL,?_⟩
  filter_upwards [anchor,w.core_root i hk M,w.normal_slices i hk] with ε drift root tube
  intro ξ u q₀ a b t₀ κ r c A T Y h start hr left right src row init z t ht x near
  let d := h.trial z
  let y := h.center z
  let s := t-t₀
  have hs : s ∈ Ico 0 d.T := by
    refine ⟨sub_nonneg.mpr ht.1,?_⟩
    change t-t₀ < (h.trial z).T
    rw [h.trial_time]
    linarith only [ht.2]
  obtain ⟨v,hv,eq,_,distance⟩ := root h hr left right src row init z s hs x near
  have mem : v ∈ Icc (a 0) (b 0) := by rw [left,right]; exact hv
  let z' : Icc a b := ⟨_,normalLabel_mem y mem⟩
  let P := d.F (atLabel s z')
  have interval := (tube d hr left right src (h.trial_last z) y (h.zero z)).1 s hs
  have rate := (drift h src row init z s hs).1
  have upper : d.q.J P ≤ poleCost (tubeLow i k) (tubeHigh i w) L ε
      (d.T-s) (x-label (Y z)) :=
    spacing_le_cost (tubeLow_pos i hk) (tubeHigh_pos i w) (interval.bounds v hv).2 distance rate
  have sm : Smooth d.q P := (d.data s hs z').1
  have read := h.normal_read start z mem hs
  dsimp only at read
  rw [show t₀+s=t by unfold s; ring,eq] at read
  have grad : D db u.sol (event t x z) = D db d.q.u (d.q.graph P) :=
    read.2.2 [some 0]
  have duration : t₀+T z-t = d.T-s := by
    change t₀+T z-t = (h.trial z).T-(t-t₀)
    rw [h.trial_time]
    ring
  rw [duration,grad,← row,← d.row,(cartesian_gradient sm).2]
  exact (mul_inv_cancel₀ sm.valid.positive.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right upper (inv_pos.mpr sm.valid.positive).le)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.core_pole
