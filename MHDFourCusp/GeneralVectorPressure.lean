import MHDFourCusp.GeneralVectorFirst
import MHDFourCusp.TiltedRestartPencilRoom

/-!
# Pressure margins for a variable magnetic reference field
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.Centered
open Cusp FullShear FullBoundary Set Filter Topology
open Divergence (Point)
open scoped ContDiff
variable {U : State} {W : Set State} {ρ : ℝ} {datum : Cauchy.Datum}
    {u : Development (Cauchy.problem W datum)}
open PressureRows (Chart CartesianJet Eigen pressureX pressureY jetAt forward)
open PressureWord (step)

theorem pressure_input_room (ell : Row) (κ γ : ℝ) (hκ : 0 < κ) (hγ : 0 < γ)
    (q₀ q : CartesianJet)
    (hX₀ : γ ≤ pressureX ell q₀)
    (hU₀ : dist q₀.1 U ≤ κ)
    (hY₀ : ‖pressureY ell q₀‖ ≤ κ*pressureX ell q₀)
    (hU : ‖q.1-q₀.1‖ ≤ κ/2)
    (hX : |pressureX ell q-pressureX ell q₀| ≤ γ/4)
    (hY : ‖pressureY ell q-pressureY ell q₀‖ ≤ κ*γ/4) :
    0 < pressureX ell q ∧ dist (PressureRows.input ell q) (U,0) < 2*κ := by
  have hγ' : γ*3/4 ≤ pressureX ell q := by linarith only [(abs_le.mp hX).1,hX₀]
  have hPX : 0 < pressureX ell q := (by positivity : 0 < γ*3/4).trans_le hγ'
  have hdist : dist q.1 U < 2*κ := by
    have ht := dist_triangle q.1 q₀.1 U
    rw [dist_eq_norm q.1 q₀.1] at ht
    linarith only [hU,hU₀,ht,hκ]
  have hy1 : ‖pressureY ell q‖ ≤ κ*pressureX ell q₀+κ*γ/4 := by
    rw [show pressureY ell q = (pressureY ell q-pressureY ell q₀)+pressureY ell q₀ by abel]
    exact (norm_add_le _ _).trans (add_le_add hY hY₀) |>.trans_eq (by ring)
  have hx1 : κ*pressureX ell q₀ ≤ κ*(pressureX ell q+γ/4) :=
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hX).1]) hκ.le
  have hy2 : ‖pressureY ell q‖ < (2*κ)*pressureX ell q := by
    nlinarith only [hy1,hx1,mul_le_mul_of_nonneg_left hγ' hκ.le,mul_pos hκ hγ]
  exact (PressureRows.admissible_iff (show 0 < 2*κ by positivity)).mp ⟨hPX,hdist,hy2⟩

theorem Room.pressure (room : Room U W ρ) {I : Type} (hu : Greatest u)
    (E d : ℝ) (hE : 0 ≤ E) (hd : 0 < d)
    (R T : I → Space → ℝ) (g : I → Datum)
    (hDat : ∀ i, Trace U u ρ E d (R i) (T i) (g i)) :
    ∀ (e : Eigen) (κ γ δ L M : ℝ), 0 < κ → 0 < γ → 0 < δ →
      ∃ τ > 0, ∀ i x (t : ℝ), T i x-R i x = d → t ∈ Ioc 0 τ → x 0 ∈ Ioo L M →
        let p₀ := event (R i x) x
        let p := event (t+R i x) x
        γ ≤ pressureX e.ℓ (jetAt u.sol p₀) →
        dist (u.sol p₀) U ≤ κ →
        ‖pressureY e.ℓ (jetAt u.sol p₀)‖ ≤ κ*pressureX e.ℓ (jetAt u.sol p₀) →
        (p ∈ u.dom ∧ 0 < Cartesian.time 2 p ∧ Cartesian.longitudinal 2 p ∈ Ioo L M ∧
          0 < pressureX e.ℓ (jetAt u.sol p) ∧ dist (PressureRows.input e.ℓ (jetAt u.sol p)) (U,0) < 2*κ) ∧
          ContDiffAt ℝ ∞ u.sol p ∧ γ/2 ≤ pressureX e.ℓ (jetAt u.sol p) ∧
          |e.ℓ (u.sol p)-e.ℓ (u.sol p₀)| ≤ δ/2 := by
  intro e κ γ δ L M hκ hγ hδ
  obtain ⟨C,hC,τ₀,hτ₀,hdrift⟩ := room.first hu E d hE hd R T g hDat
  let D := ‖e.ℓ‖*C
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) hC
  let η := min τ₀ (min (κ/(2*(C+1))) (min (γ/(4*(D+1))) (κ*γ/(4*(D+1)))))
  let τ := min η (δ/(2*(D+1)))
  have hη : 0 < η := lt_min hτ₀ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hτ : 0 < τ := lt_min hη (by positivity)
  refine ⟨τ,hτ,?_⟩
  intro i x t hgap ht hx p₀ p hX₀ hU₀ hY₀
  have ht0 : t ≤ η := ht.2.trans (min_le_left _ _)
  obtain ⟨hdom,hs,hU,hfirst⟩ := hdrift i x t hgap ⟨ht.1,ht0.trans (min_le_left _ _)⟩
  have ht₁ : C*t ≤ κ/2 := by
    have h := ht0.trans ((min_le_right τ₀ _).trans (min_le_left (κ/(2*(C+1))) _))
    have h' := (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp h
    nlinarith only [h',ht.1]
  have ht₂ : D*t ≤ γ/4 := by
    have h := ht0.trans ((min_le_right τ₀ _).trans
      ((min_le_right (κ/(2*(C+1))) _).trans (min_le_left (γ/(4*(D+1))) _)))
    have h' := (le_div_iff₀ (by positivity : 0 < 4*(D+1))).mp h
    nlinarith only [h',ht.1]
  have ht₃ : D*t ≤ κ*γ/4 := by
    have h := ht0.trans ((min_le_right τ₀ _).trans
      ((min_le_right (κ/(2*(C+1))) _).trans (min_le_right (γ/(4*(D+1))) _)))
    have h' := (le_div_iff₀ (by positivity : 0 < 4*(D+1))).mp h
    nlinarith only [h',ht.1]
  have hrow (j : PressureWord.Index) :
      |e.ℓ (step j u.sol p)-e.ℓ (step j u.sol p₀)| ≤ D*t := by
    rw [← map_sub,← Real.norm_eq_abs]
    exact ((e.ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hfirst j)
      (norm_nonneg _))).trans_eq (by dsimp only [D]; ring)
  have hX : |pressureX e.ℓ (jetAt u.sol p)-pressureX e.ℓ (jetAt u.sol p₀)| ≤ γ/4 :=
    (hrow (some 0)).trans ht₂
  have hY : ‖pressureY e.ℓ (jetAt u.sol p)-pressureY e.ℓ (jetAt u.sol p₀)‖ ≤ κ*γ/4 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ κ*γ/4)]
    intro j
    rw [Real.norm_eq_abs]
    exact (hrow (some j.succ)).trans ht₃
  have hroom := pressure_input_room e.ℓ κ γ hκ hγ (jetAt u.sol p₀) (jetAt u.sol p)
    hX₀ hU₀ hY₀ (hU.trans ht₁) hX hY
  have hvalue : |e.ℓ (u.sol p)-e.ℓ (u.sol p₀)| ≤ δ/2 := by
    have hδt := (le_div_iff₀ (by positivity : 0 < 2*(D+1))).mp (ht.2.trans (min_le_right η _))
    have hDt : D*t ≤ δ/2 := by nlinarith only [hδt,ht.1]
    rw [← map_sub,← Real.norm_eq_abs]
    exact ((e.ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg _))).trans
      (by rw [← mul_assoc]; exact hDt)
  refine ⟨⟨hdom,?_,?_,hroom.1,hroom.2⟩,hs,by linarith only [(abs_le.mp hX).1,hX₀,hγ],hvalue⟩
  · change 0 < clock p
    rw [show clock p = t+R i x from clock_event _ _]
    exact add_pos ht.1 ((hDat i).positiveCut x)
  · have he : Cartesian.longitudinal 2 p = x 0 := by
      change Cartesian.longitudinal 2 (event (t+R i x) x) = x 0
      have hn : normalPoint (x 0) (fun j => x j.succ) = x := by
        funext j; cases j using Fin.cases <;> rfl
      conv_lhs => rw [← hn,event_normalPoint, FullAtlas.long_event]
    rw [he]
    exact hx

end MHDFourCusp.MHD.GraphVector.Centered
end
#print axioms MHDFourCusp.MHD.GraphVector.Centered.pressure_input_room
#print axioms MHDFourCusp.MHD.GraphVector.Centered.Room.pressure
