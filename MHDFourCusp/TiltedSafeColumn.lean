import MHDFourCusp.TiltedContactBand
import MHDFourCusp.FirstCoreWords

/-!
# Safe physical values in a full subcolumn up to contact

The core width is fixed before the small amplitude and the
perturbation. Every positive-time point after entry is read from
the actual solution in the pressure chart, on its original lift.
-/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label)
open Collar (fixedEigen)
open CartesianEnergy (perturbedProblem)
open Cauchy.CuspRoof (lift)
open scoped ContDiff

theorem Budget.safe_column (v : Budget) (i : Family) {k P : ℝ} (hk : 0 < k)
    (hP : 0 < P) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ r c A lo hi : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε (ε*P) v a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      0 < lo → hi ≤ 2*ε^50 → ContactGraph u q₀ t₀ (ε*P) lo hi T Y →
      let X := fun y => label (Y y)
      let w := coreWidth i k v.Δ*ε^6
      ContDiff ℝ 10 h.label ∧ ContDiff ℝ 11 T ∧ ContDiff ℝ 10 X ∧
      (∀ j y, X (Terminal.turn j y) = X y) ∧
      (∀ p q, Cauchy.top (lift (ε^50) w T X) p - Cauchy.top (lift (ε^50) w T X) q ≤ 1/64*dist p q) ∧
      (∀ x y, |x-X y| < w → ∀ t ∈ Ico 0 (t₀+T y), event t x y ∈ u.dom) ∧
      (∀ x y, |x-X y| < w → ∀ t, t₀ < t → t < t₀+T y →
        u.sol (event t x y) ∈ Metric.closedBall MHD.rest η ∧
        ContDiffAt ℝ ∞ u.sol (event t x y)) := by
  obtain ⟨C,hC,price⟩ := v.position_small i hk M
  obtain ⟨_,ball⟩ := CartesianEnergy.exists_ball
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), (1+M)*ε < η :=
    (show ContinuousAt (fun e : ℝ => (1+M)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hη)
  filter_upwards [v.column_graph i hk hP M,price,v.words_off_contact i hk M ball,
    Cauchy.CuspRoof.one hP (coreWidth_pos i hk v.hΔ) hC,
    small.filter_mono nhdsWithin_le_nhds] with ε col pos words slope tiny
  intro ξ u q₀ a b t₀ r c A lo hi T Y h start hr left right down up src row init min max g X w
  obtain ⟨sl,st,sx,per,_,cols⟩ :=
    col h start hr left right down up src row init min max g
  have px := (pos h start hr left right down up src row init).2
  refine ⟨sl,st,sx,per,?_,?_,?_⟩
  · exact slope max (fun y => ⟨min.trans_le (g.bounds y).1,(g.bounds y).2⟩) g.slope sx px
  · intro x y hx
    exact cols x y (hx.trans_le (mul_le_mul_of_nonneg_right
      (coreWidth_le i hk v.hΔ) (by positivity)))
  intro x y hx t ht before
  obtain ⟨_,_,get⟩ := words _ (sub_pos.mpr before)
  have range := get h start hr left right down up src row init y t x ht before
    (le_add_of_nonneg_right (abs_nonneg _)) hx
  exact ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact range.2.2.1.trans tiny.le),range.2.1⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.safe_column
