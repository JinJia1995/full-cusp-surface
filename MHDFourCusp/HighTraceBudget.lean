import MHDFourCusp.HighTrace

/-!
# Trace estimates under an energy bound in units of ε⁻²

Multiplication of the Sobolev budget by ε² leaves at most the
original collar cost. Taking the square root loses one power of ε.
Over the short remaining interval, the resulting time modulus is
still smaller than ε⁵.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box)
open MHD.CartesianEnergy (bottom top)
open ClockVariation

variable {ε Y : ℝ}

theorem trace_budget_scaled (B : Box) (A M : ℝ) (he : 0 < ε) (hu : ε ≤ 1) :
    ε^2 * Sobolev.budget B A (M / ε^2) ≤ Sobolev.budget B A M := by
  unfold Sobolev.budget
  rw [mul_add,mul_div_cancel₀ _ (pow_pos he 2).ne']
  exact add_le_add (mul_le_of_le_one_left (by positivity) (pow_le_one₀ he.le hu)) le_rfl

theorem trace_factor_scaled (B : Box) (A M : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (he : 0 < ε) (hu : ε ≤ 1) :
    Sobolev.factor B C A (M / ε^2) ≤ Sobolev.factor B C A M / ε := by
  have hs := Real.sqrt_le_sqrt (trace_budget_scaled B A M he hu)
  rw [Real.sqrt_mul (sq_nonneg ε),Real.sqrt_sq he.le] at hs
  rw [Sobolev.factor,Sobolev.factor,le_div_iff₀ he,mul_assoc,mul_comm _ ε]
  exact mul_le_mul_of_nonneg_left hs hC

/-- The time interval and the cutoff can vary between extensions.
The same Y works at all amplitudes and all orders above the threshold. -/
theorem trace_extensions_scaled (δ : ℝ) (hd : 0 < δ) (A M : ℝ) :
    ∃ Y > (0 : ℝ), ∀ {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ}
      {κ E D c ε : ℝ} {n : ℕ}, 0 < ε → ε ≤ 1 →
      B.lo = bottom δ → B.hi = top δ → 16 ≤ n →
      Top.Tube B f v rest κ E D c →
      (∀ s ∈ Icc B.start B.stop, Sobolev.Collar B f n A s) →
      (∀ s ∈ Icc B.start B.stop, ε^2 * Hierarchy.direct B f n s ≤ M) →
      TerminalTrace.Controlled B f c (Y/ε) := by
  obtain ⟨C,hC,Y,hY,h⟩ := trace_factor δ hd A M
  refine ⟨Y,hY,?_⟩
  intro B f v κ E D c ε n he hu hl hh hn ht ha hm
  obtain ⟨hs,hf⟩ := h hl hh
  refine ⟨v,rest,κ,E,D,A,M/ε^2,C,n,ht,hn,hs,hC,ha,?_,?_⟩
  · intro s h₁
    rw [le_div_iff₀ (pow_pos he 2),mul_comm]
    exact hm s h₁
  exact (trace_factor_scaled B A M hC he hu).trans
    (div_le_div_of_nonneg_right hf he.le)

theorem trace_scaled_le (hY : 0 < Y) (he : 0 < ε) (hu : ε ≤ 1) :
    Y/ε * ε^22 ≤ Y := by
  rw [pow_succ' ε 21,← mul_assoc,div_mul_cancel₀ _ he.ne']
  exact mul_le_of_le_one_right hY.le (pow_le_one₀ he.le hu)

/-- Pull out the twenty-five powers of ε contributed by the time
length. The two inverse powers come from the trace cost and the
compression rate. -/
theorem trace_radius_eq (i : Family) (Y : ℝ) (he : 0 < ε) :
    TerminalTrace.radius (fraction i*ε) (Y/ε) (2*ε^50) =
      (2*Y/fraction i * Real.sqrt (((1+1/20)*fraction i*2)*ε) * ε^18) * ε^5 := by
  have ht : (1+1/20)*(fraction i*ε)*(2*ε^50) =
      (((1+1/20)*fraction i*2)*ε) * (ε^25)^2 := by ring
  rw [TerminalTrace.radius,ht,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (pow_pos he _).le]
  field_simp [he.ne',(fraction_pos i).ne']
  ring

theorem trace_radius_small (i : Family) (Y : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      TerminalTrace.radius (fraction i*ε) (Y/ε) (2*ε^50) ≤ ε^5 := by
  let f := fun ε : ℝ => 2*Y/fraction i * Real.sqrt (((1+1/20)*fraction i*2)*ε) * ε^18
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have hs : ∀ᶠ ε in 𝓝 (0:ℝ), f ε < 1 :=
    hf.eventually_lt continuousAt_const (by simp [f])
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs,Ioc_mem_nhdsGT zero_lt_one] with ε hε h₁
  have he : 0 < ε := h₁.1
  rw [trace_radius_eq i Y he]
  exact mul_le_of_le_one_left (pow_pos he _).le hε.le

end MHDFourCusp.Terminal.EntranceCell
end
