import StrongParts
import CellStrong
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Interpolation of three consecutive spatial derivatives

Integration by parts moves the last derivative from one factor to
the other. We identify each integral with the inner product of the
corresponding spatial jets in L². Cauchy–Schwarz then gives the
estimate with constant one, including when either outer norm vanishes.
-/
namespace Cusp.Cartesian
open Set SimpleWave StripNorm Chain MeasureTheory
open scoped ContDiff InnerProductSpace

variable {n : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 2400000 in
theorem strong_interpolate (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (a : ℝ) (ha : 0 < a) {r t : ℝ} (gap : r < a)
    {U V : Space n → E} (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V)
    (pu : ∀ i, Function.Periodic U ((axes hr period hp).period i))
    (pv : ∀ i, Function.Periodic V ((axes hr period hp).period i))
    (outside : ∀ x, time n x = t → r < |longitudinal n x| → U x = V x)
    (α : List (Index n)) (hn : none ∉ α) (j : Fin (n+1)) :
    let d := fun β =>
      Reg.smoothJet e (lower a) (upper a period) (Axes.origin e none) (spatial n) t U hu β -
      Reg.smoothJet e (lower a) (upper a period) (Axes.origin e none) (spatial n) t V hv β
    ‖d (α ++ [some j])‖ ^ 2 ≤ ‖d α‖ * ‖d (α ++ [some j, some j])‖ := by
  intro d
  let μ := Cell.cellVolume (lower a) (upper a period)
  let F := fun (β : List (Index n)) (z : Icc (lower a) (upper a period)) =>
    mixed e β U (Axes.origin e none t + spatial n z.val) -
    mixed e β V (Axes.origin e none t + spatial n z.val)
  have rep (β : List (Index n)) : ⇑(d β) =ᵐ[μ] F β := by
    unfold d Reg.smoothJet
    rw [← MemLp.toLp_sub]
    exact ((Reg.cell_jet_mem e (lower a) (upper a period) (Axes.origin e none) (spatial n) t U hu β).sub
      (Reg.cell_jet_mem e (lower a) (upper a period) (Axes.origin e none) (spatial n) t V hv β)).coeFn_toLp
  have pair (β γ : List (Index n)) :
      ⟪d β, d γ⟫_ℝ = ∫ z, ⟪F β z, F γ z⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rep β,rep γ] with z hβ hγ
    rw [hβ,hγ]
  have square := pair (α ++ [some j]) (α ++ [some j])
  simp only [real_inner_self_eq_norm_sq] at square
  have balance : ‖d (α ++ [some j])‖ ^ 2 + ⟪d α, d (α ++ [some j, some j])⟫_ℝ = 0 := by
    rw [square,pair]
    exact strong_parts hr hp a ha gap hu hv pu pv outside α hn j
  exact (eq_neg_of_add_eq_zero_left balance).le.trans
    ((neg_le_abs _).trans (abs_real_inner_le_norm _ _))

end Cusp.Cartesian
