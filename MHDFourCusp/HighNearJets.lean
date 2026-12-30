import MHDFourCusp.HighCauchy
import MHDFourCusp.HighDriftBarrier

/-!
# Low derivatives from the drift of the packed words

A bound of 2 ε⁵ for the change of every word through order thirteen
also bounds the change of each first derivative by ε² when ε ≤ 1/2.
Consequently the residual and its first derivatives remain of order
ε², while the normal derivative of the spacing retains its unscaled
bound. The argument uses agreement of the initial germs only.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureWord.SmallCoefficient (Low)
open FullBoundary (Development)

variable {i : Family} {ε R ρ δ L κ M K H V G I Z J Λ A W X : ℝ} {n q n₀ : ℕ}
  {B b : Box} {f g : PressureRows.Chart} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i}

private theorem drift_le_square (he : 0 < ε) (hu : ε ≤ 1/2) : 2*ε^5 ≤ ε^2 := by
  have h₁ : ε ≤ 1 := hu.trans (by norm_num)
  have h₂ : 2*ε ≤ 1 := by linarith only [hu]
  calc
    2*ε^5 = (2*ε) * ε^4 := by ring
    _ ≤ ε^4 := mul_le_of_le_one_left (pow_pos he _).le h₂
    _ ≤ ε^2 := pow_le_pow_of_le_one he.le h₁ (by decide)

theorem SmallJetFace.near (hf : SmallJetFace b g ε J) (he : 0 < ε)
    (hu : ε ≤ 1/2) (h : Near b g ε) :
    b.On (fun z => Low g z ε (J+1)) := by
  have hs := drift_le_square he hu
  intro s ht z hz
  have hb := h s ht ⟨z,hz⟩
  exact (hf z hz).change he (hu.trans (by norm_num))
    ((hb [] (by decide)).trans hs) (fun j => (hb [j] (by simp)).trans hs)

namespace HighCell
variable (c : HighCell n q ρ δ L κ M K H V G I Z J Λ n₀ A W X B u w)
  (hm : MatchesFace B (chart u w ρ) b g) (h : Near b g ε) (hu : ε ≤ 1/2)
include c hm h hu

theorem near_word (α : Word) (ha : α.length ≤ 13) (hn : α.length ≤ n) :
    b.On (fun z => ‖jet α (state g) z‖ ≤ A+1) := by
  have he := c.clock.scale.pos
  have h₁ : ε ≤ 1 := hu.trans (by norm_num)
  have hs : 2*ε^5 ≤ 1 := (drift_le_square he hu).trans (pow_le_one₀ he.le h₁)
  intro s ht z hz
  have hb := (h s ht ⟨z,hz⟩ α ha).trans hs
  have hz' : z ∈ Icc B.lo B.hi := hm.cell ▸ hz
  have h₀ := (c.derivatives.regular _ (left_mem_Icc.mpr B.time) z hz').packed α hn
  have ha' : ‖jet α (state g) (event b.start z)‖ ≤ A := by
    rw [hm.time,(jet_congr (hm.state_germ z hz') α).eq_of_nhds]
    exact h₀
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hb)).trans
    (add_le_add ha' le_rfl)

theorem near_derivative (hn : 1 ≤ n) :
    b.On (fun z => ∀ j, ‖PressureWord.gradient (state g) z j‖ ≤ A+1) :=
  fun s ht z hz j => c.near_word hm h hu [j] (by simp) hn s ht z hz

theorem near_second (hn : 2 ≤ n) : Second b g (A+1) :=
  fun s ht z hz j k => c.near_word hm h hu [j,k] (by simp) hn s ht z hz

theorem near_low : b.On (fun z => Low g z ε (J+1)) :=
  ((SmallJetFace.of_box c.jet).transfer hm).near c.clock.scale.pos hu h

theorem near_bounds (hn : 2 ≤ n) :
    Second b g (A+1) ∧
    b.On (fun z => ∀ j, ‖PressureWord.gradient (state g) z j‖ ≤ A+1) ∧
    b.On (fun z => Low g z ε (J+1)) :=
  ⟨c.near_second hm h hu hn,c.near_derivative hm h hu (by omega),c.near_low hm h hu⟩

end HighCell
end MHDFourCusp.Terminal.EntranceCell
end
