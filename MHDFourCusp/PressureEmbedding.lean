import MHDFourCusp.PressureEmbeddingClosure

/-!
# Entrance criteria for the pressure energy and the low derivatives

The fixed-parameter estimate keeps the actual initial minimum. In the
scaled version the high-order coefficient may grow as ε⁻⁴. The
low-order coefficient is chosen independently of ε, so its drift is
of order ε^(49/2).
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open Top (Tube μ)
open Hierarchy (energy)

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State} {r R D c₀ : ℝ}
  {A M C L S Γ Λ I : ℝ} {N : ℕ}
  {ν δ c F δ₁ B H P W : ℝ} {K : Set Q}
  {ε κ V X Y : ℝ}

theorem highBound_eq (b : Box) (q : Chart) (c₀ M Γ Λ : ℝ) :
    highBound b q c₀ M Γ Λ =
      10 * load b M Γ Λ / c₀ * μ b q b.start ^ ((1:ℝ)/10) := by
  rw [highBound,Time.potential,show (1:ℝ)-9/10 = 1/10 by norm_num]
  ring

theorem lowBound_eq (b : Box) (q : Chart) (c₀ C A F : ℝ) :
    lowBound b q c₀ C A F =
      2 * factor b C A F / c₀ * Real.sqrt (μ b q b.start) := by
  rw [lowBound,Time.potential,show (1:ℝ)-1/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  ring

private theorem potential_mono {m s x y : ℝ} (hm : 0 ≤ m) (hc : 0 < c₀)
    (hs : s < 1) (hxy : x ≤ y) :
    Time.potential s x c₀ m ≤ Time.potential s y c₀ m :=
  mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hxy (mul_pos hc (sub_pos.mpr hs)).le)
    (Real.rpow_nonneg hm _)

namespace Embeds
variable (e : Embeds b C) (hC : 0 ≤ C) (h : Tube b q cut u r R D c₀)
  (g : Recovery.Bounds q.e u r R δ₁ B H P W K)
  (a : Bounds b q cut ν δ c F) (hn : 16 ≤ N)
  (hc : ∀ y ∈ Icc b.start b.stop, Collar b q N A y)
  (hi : Low b q I b.start)
  (hs : constant b C A (Hierarchy.constant H P * M) L ≤ S)
  (hm : 0 ≤ M) (hΓ : 0 ≤ Γ) (hΛ : 0 ≤ Λ)
  (step : Trial b q cut ν N S M Γ Λ)
include e hC h g a hn hc hi hs hm hΓ hΛ step

/-- The high and low margins involve the entrance spacing to powers
1/10 and 1/2 respectively. Both bounds hold on the entire strip. -/
theorem fixed (he : energy b q cut ν N b.start + highBound b q c₀ M Γ Λ < M)
    (hl : I + lowBound b q c₀ C A (Hierarchy.constant H P * M) ≤ L) :
    ∀ t ∈ Icc b.start b.stop,
      Improved b q cut ν N S M L (highBound b q c₀ M Γ Λ)
        (lowBound b q c₀ C A (Hierarchy.constant H P * M)) t :=
  e.improve hC h g a hn hc hi le_rfl hl hs hm hΓ hΛ step le_rfl he

/-- X and Y are bounds on the coefficients before multiplication by
the small powers of ε. They may be fixed uniformly on a family of
pressure strips. -/
theorem scaled (scale : ShortStrip.Scale (μ b q) b.start c₀ V κ ε)
    (hx : 0 ≤ X) (hx' : load b M Γ Λ ≤ X / ε^4)
    (hy : factor b C A (Hierarchy.constant H P * M) ≤ Y)
    (he : energy b q cut ν N b.start + ShortStrip.high V κ X ε < M)
    (hl : I + ShortStrip.low V κ Y ε ≤ L) :
    ∀ t ∈ Icc b.start b.stop,
      Improved b q cut ν N S M L (ShortStrip.high V κ X ε) (ShortStrip.low V κ Y ε) t := by
  have hp := (h.clock.pos _ (left_mem_Icc.mpr b.time)).le
  have hr := (factor_nonneg b hC _ _).trans hy
  exact e.improve hC h g a hn hc hi
    ((potential_mono hp h.rate (by norm_num) hy).trans (ShortStrip.low_bound scale hp hr))
    hl hs hm hΓ hΛ step
    ((potential_mono hp h.rate (by norm_num) hx').trans (ShortStrip.high_bound scale hp hx)) he

end Embeds
end MHDFourCusp.MHD.PressureWord.Sobolev
end
