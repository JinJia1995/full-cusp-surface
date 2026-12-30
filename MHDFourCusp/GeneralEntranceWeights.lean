import MHDFourCusp.GeneralEntranceSmall
import MHDFourCusp.GeneralEntranceReciprocal
import MHDFourCusp.PressureEigenScale

/-!
# Reciprocal spacing in the actual pressure coordinates
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryWeights) "Σ₁" => Sample c i B J N k n

theorem actual_gap (s : Σ₁) (hk : 2 ≤ k) :
    let a := s.ε * (s.t-s.u) + s.l^2
    a / trueCost B J ≤ s.thickness s.target ∧ s.thickness s.target ≤ trueCost B J * a := by
  obtain ⟨E,e⟩ := has_row i s.ready.inlet.hb s.pos
  exact s.ready.actual_spacing hk s.accurate s.time s.label s.θ E e.signed

theorem thickness_lower (s : Σ₁) (hk : 2 ≤ k) :
    s.ε^51 ≤ 2*trueCost B J*s.thickness s.target := by
  have cost : 0 < trueCost B J := mul_pos (by norm_num) s.ready.inlet.cost_pos
  have low := (div_le_iff₀ cost).mp (s.actual_gap hk).1
  have ht : s.ε^50 / 2 ≤ s.t-s.u := by linarith only [s.time.2]
  rw [pow_succ]
  linarith only [low,mul_le_mul_of_nonneg_left ht s.pos.le,sq_nonneg s.l]

theorem thickness_pos (s : Σ₁) (hk : 2 ≤ k) : 0 < s.thickness s.target := by
  have cost : 0 < trueCost B J := mul_pos (by norm_num) s.ready.inlet.cost_pos
  exact pos_of_mul_pos_right ((pow_pos s.pos 51).trans_le (s.thickness_lower hk))
    (by positivity)

theorem thickness_weight {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (fun (s : Σ₁) y =>
      s.ε^(51*(j+1)) * (s.thickness y)⁻¹) := by
  simp only [pow_mul]
  refine inverse_weighted (r := fun (s : Σ₁) => s.ε^51)
    (thickness_words hk hN hn hJ h₂) (fun s => s.thickness_pos h₂)
    (fun s => ⟨pow_pos s.pos _, pow_le_one₀ s.pos.le s.unit⟩) ?_
  refine ⟨max 0 (2*trueCost B J), le_max_left _ _, fun s => ?_⟩
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (pow_pos s.pos _) (inv_pos.mpr (s.thickness_pos h₂))),
    ← div_eq_mul_inv]
  exact ((div_le_iff₀ (s.thickness_pos h₂)).mpr (s.thickness_lower h₂)).trans (le_max_right _ _)

/-- Quotients of a small error by the true spacing, with a prescribed
power of ε left over after all the ordered derivatives. -/
theorem after_division {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Type} {σ : S → Σ₁} {f : S → Point → E} {a j : ℕ}
    (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 1 ≤ n) (hJ : 1 < J) (h₂ : 2 ≤ k)
    (hf : SmoothJetBound (target ∘ σ) j (fun s y =>
      ((σ s).ε^(51*(j+1)+a))⁻¹ • f s y)) :
    SmoothJetBound (target ∘ σ) j (fun s y =>
      ((σ s).ε^a)⁻¹ • ((σ s).thickness y)⁻¹ • f s y) := by
  apply ((resample (thickness_weight hk hN hn hJ h₂) σ).smul hf).germ
  intro s
  filter_upwards with y
  simp only [Function.comp_apply,smul_smul,pow_add,mul_inv]
  congr 1
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (pow_pos (σ s).pos _).ne',one_mul,mul_comm]

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.actual_gap
#print axioms MHDFourCusp.MHD.General.Entry.Sample.thickness_lower
#print axioms MHDFourCusp.MHD.General.Entry.Sample.thickness_pos
#print axioms MHDFourCusp.MHD.General.Entry.Sample.thickness_weight
#print axioms MHDFourCusp.MHD.General.Entry.Sample.after_division
