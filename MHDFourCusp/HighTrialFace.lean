import MHDFourCusp.HighCauchy
import MHDFourCusp.HighIncomingFace
import MHDFourCusp.LowerMatrixAgreement

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box event)
open LowerMatrix (normalized units)
open MHD.CartesianEnergy (perturbedProblem)
open FullBoundary (Development)

theorem normalized_low_derivative {f : PressureRows.Chart} {x : Point} {ε J : ℝ}
    (he : 0 < ε) (hu : ε ≤ 1) (h : Smooth f x)
    (hj : 0 ≤ J) (low : SmallCoefficient.Low f x ε J) (j : Index) :
    ‖PressureWord.gradient (normalized ε ∘ state f) x j‖ ≤ J := by
  have eq : PressureWord.gradient (normalized ε ∘ state f) x j = units ε (PressureWord.gradient (state f) x j) :=
    jet_linear h.packed (units ε) [j]
  rw [eq]
  let d := PressureWord.gradient (state f) x j
  change ‖normalized ε d‖ ≤ J
  have hε := mul_le_of_le_one_right hj hu
  have hweak : ‖ε⁻¹ • d.2.2‖ ≤ J := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_comm ε J]
    have hpow : ε^2 ≤ ε := by simpa only [pow_one] using (pow_le_pow_of_le_one he.le hu (by decide : 1 ≤ 2))
    exact (low.weak j).trans (mul_le_mul_of_nonneg_left hpow hj)
  have hsp : |d.2.1.1| ≤ J := by
    by_cases h' : j = normalIndex
    · subst j; exact low.label
    · exact (low.other j h').trans hε
  rw [normalized,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  exact max_le ((low.physical j).trans hε)
    (max_le (max_le (by simpa only [Real.norm_eq_abs] using hsp) ((low.tilt j).trans hε)) hweak)

variable {i : Family}
    {ρ δ L κ M K H V G I Z J O A W X ε R : ℝ} {n q n₀ : ℕ}
    {τ a x : Family → ℝ} {U : PlaneRays.Profile}
    {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    {w : Reference ε 1 R U τ a x i} {B : Box}

theorem HighCell.normal_face
    (c : HighCell n q ρ δ L κ M K H V G I Z J O n₀ A W X B u w)
    (he : 0 < ε) (hu : ε ≤ 1) (hr : ReserveSmall i ε ρ L κ M J) :
    NormalFace B (chart u w ρ) ε (stateBound i ρ L κ M + 1) (max 1 J) := by
  have hs := left_mem_Icc.mpr B.time
  refine ⟨?_,?_⟩
  · intro z hz
    let v := state (chart u w ρ) (event B.start z)
    have hbase : ‖v‖ ≤ stateBound i ρ L κ M := c.energy.top.bounded _ hs z hz
    have hres : ‖ε⁻¹ • v.2.2‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_one]
      exact ((c.jet _ hs z hz).residual).trans (le_trans (le_add_of_nonneg_right (by positivity)) hr.residual)
    have hbound : 1 ≤ stateBound i ρ L κ M + 1 :=
      le_add_of_nonneg_left (stateBound_pos _ _ _ _ _).le
    have hbase' := hbase.trans (le_add_of_nonneg_right zero_le_one)
    change ‖normalized ε v‖ ≤ _
    rw [normalized,Prod.norm_def,Prod.norm_def]
    exact max_le ((norm_fst_le v).trans hbase')
      (max_le ((norm_fst_le v.2).trans ((norm_snd_le v).trans hbase')) (hres.trans hbound))
  intro z hz j
  have hJ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (c.jet _ hs z hz).residual) (pow_pos he 2)
  exact (normalized_low_derivative he hu (c.strip.smooth _ hs z hz) hJ (c.jet _ hs z hz) j).trans
    (le_max_right _ _)

theorem HighCell.pressure_trace
    (c : HighCell n q ρ δ L κ M K H V G I Z J O n₀ A W X B u w)
    (he : 0 < ε) (hu : ε ≤ 1) (hr : ReserveSmall i ε ρ L κ M J)
    (floor : LowerMatrix.Face B (chart u w ρ) (lower i))
    (small : Leading.shift i L ρ * ε ≤ i.k/50) :
    PressureTrace i B (chart u w ρ) ε (stateBound i ρ L κ M + 1) (max 1 J) := by
  refine ⟨c.normal_face he hu hr,floor,?_⟩
  have hs := left_mem_Icc.mpr B.time
  obtain ⟨z,hz⟩ := (c.strip.minimum hs).1
  refine ⟨z,z.property,hz.le.trans ?_⟩
  have hb := (abs_le.mp c.clock.entrance).2
  linarith only [hb,mul_le_mul_of_nonneg_right small (pow_pos he 51).le]

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.HighCell.pressure_trace
