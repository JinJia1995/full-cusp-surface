import MHDFourCusp.SmallMassCell
import MHDFourCusp.HighTraceBudget

/-!
# From the running energy to the low pressure derivatives

The mass comparison transfers a bound on the running energy to the
direct sum after multiplication by ε². The resulting trace constant
is of order ε⁻¹. Over a time interval of length at most 2 ε⁵⁰ the
time modulus still bounds the change of every jet through order
thirteen by ε⁵. The word of length zero is included.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.CartesianEnergy (bottom top)
open LowerMatrix (normalized)
open ClockVariation (fraction)

variable {i : Family} {b : Box} {f : PressureRows.Chart} {v : ℝ → ℝ}
  {κ E D ν l c L R ε C M Y σ s t τ : ℝ} {n : ℕ}

/-- Only the positivity of the comparison constant is needed to pass
from an upper energy bound to an upper bound on the direct sum. -/
theorem MassControl.direct_scaled (p : MassControl i κ R C) (he : 0 < ε) (hu : ε ≤ 1)
    (hf : f.e = branch i ε) (ht : Top.Tube b f v rest κ E D σ)
    (ha : Bounds b f v ν l c L)
    (hk : b.On (fun z => normalized ε (state f z) ∈ rangeSet κ R))
    (hm : ∀ y ∈ Icc b.start b.stop, Hierarchy.energy b f v ν n y ≤ M) :
    ∀ y ∈ Icc b.start b.stop, ε^2 * Hierarchy.direct b f n y ≤ C * M :=
  fun y hy => (p.recovery he hu hf ht ha hk n hy).trans
    (mul_le_mul_of_nonneg_left (hm y hy) (zero_le_one.trans p.one))

/-- The same trace modulus applies between any two times of the closed
regular interval. In particular, it applies to its last face. -/
theorem trace_drift (h : TerminalTrace.Controlled b f σ Y)
    (ht : t ∈ Icc b.start b.stop) (hs : s ∈ Icc b.start t) (hτ : t-s ≤ τ)
    (z : Top.Cell b) (α : Word) (hα : α.length ≤ 13) :
    ‖jet α (state f) (event t z) - jet α (state f) (event s z)‖ ≤
      TerminalTrace.radius σ Y τ := by
  obtain ⟨cut,u,r,R',D',A,M',O,N,g,hn,hb,hO,hc,hm,hY⟩ := h
  have hx : Icc b.start t ⊆ Icc b.start b.stop := Icc_subset_Icc_right ht.2
  have hh := TerminalTrace.holder hb hO g hn (fun y hy => hc y (hx hy))
    (fun y hy => hm y (hx hy)) ht hs hα z.property
  have h₀ := g.rate.le
  have h₁ := (Sobolev.factor_nonneg b hO A M').trans hY
  refine hh.trans ?_
  unfold TerminalTrace.radius
  exact mul_le_mul
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY zero_le_two) h₀)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτ (mul_nonneg (by norm_num) h₀)))
    (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg zero_le_two h₁) h₀)

/-- The multiplier and its constants may be chosen afresh on each
regular interval. The bound Y is common to all such choices. -/
def Bridge (i : Family) (δ A C M Y ε : ℝ) : Prop :=
  ∀ {b : Box} {f : PressureRows.Chart} {v : ℝ → ℝ}
    {κ E D ν l c L R : ℝ} {n : ℕ},
    0 < ε → ε ≤ 1 → b.lo = bottom δ → b.hi = top δ → 16 ≤ n →
    b.stop-b.start ≤ 2*ε^50 → f.e = branch i ε → MassControl i κ R C →
    Top.Tube b f v rest κ E D (fraction i*ε) → Bounds b f v ν l c L →
    b.On (fun z => normalized ε (state f z) ∈ rangeSet κ R) →
    (∀ s ∈ Icc b.start b.stop, Sobolev.Collar b f n A s) →
    (∀ s ∈ Icc b.start b.stop, Hierarchy.energy b f v ν n s ≤ M) →
    TerminalTrace.Controlled b f (fraction i*ε) (Y/ε) ∧
      ∀ z : Top.Cell b, ∀ α : Word, α.length ≤ 13 →
        ‖jet α (state f) (event b.stop z) - jet α (state f) (event b.start z)‖ ≤ ε^5

theorem bridge (i : Family) (δ A C M : ℝ) (hd : 0 < δ) :
    ∃ Y > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), Bridge i δ A C M Y ε := by
  obtain ⟨Y,hY,h⟩ := trace_extensions_scaled δ hd A (C*M)
  refine ⟨Y,hY,?_⟩
  filter_upwards [trace_radius_small i Y] with ε hr
  intro b f v κ E D ν l c L R n he hu hl hh hn hτ hf p ht ha hk hc hm
  have hs := p.direct_scaled he hu hf ht ha hk hm
  have hg := h he hu hl hh hn ht hc hs
  refine ⟨hg,fun z α hα => ?_⟩
  exact (trace_drift hg (right_mem_Icc.mpr b.time) (left_mem_Icc.mpr b.time)
    hτ z α hα).trans hr

end MHDFourCusp.Terminal.EntranceCell
end
