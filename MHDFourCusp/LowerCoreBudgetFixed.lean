import MHDFourCusp.LowerBudgetFixed
import MHDFourCusp.LowerRowProjected

/-!
# The source without a factor J

In the core the derivative of the normal multiplier pays for the
image MZ. The fraction of the compression used for each word is
chosen before summing the unweighted terms.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerTest
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (w positive lower raw)
open Recovery.Product (power Data density size scale Coefficients LowerUniform)
open StripNorm (UniformTest)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {U P m A J₀ : ℝ}

open LowerRows (price columnPrice)

open PressureRows (Eigen)
open LowerMatrix (normalized)

def projectedLevel (N : ℕ) (C L M H : ℝ) :=
  divisor N * ((price L * (1 + 2*C))^2 * H * columnPrice M H)

def projectedSingular (q : Chart) (α : Word) (x : Point) (L : ℝ) :=
  price L * image q α x * (jetNorm q x α + projectedErrNorm q x α)

variable {e : Eigen} {ε C : ℝ}
    (test : UniformTest (symbols e) Top.form K M H)
    (hz : normalized ε (state q x) ∈ K) (d : Data q N m U x)
include test hz d

theorem central_projected_fixed (he : 0 < ε) (hε : ε ≤ 1) (heq : q.e = e.scaled ε)
    (ha : α ∈ lower N) (hc : 0 < c) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hd : 0 ≤ (graph q cut ν).fields.m' x)
    (htest : projectedLevel N C L M H ≤ c * (graph q cut ν).fields.m' x)
    (herror : weight m α * projectedErrNorm q x α ≤ C *
      (major q cut ν N m M H x + m ^ (-(3:ℝ)/10) * size q N m x)) :
    (weight m α)^2 * projectedSingular q α x L ≤
      1/4 * ((weight m α)^2 * (graph q cut ν).central (field q α) x) +
        share N c * pool q cut ν N m x := by
  have hp := LowerRows.price_nonneg hL
  have hs := together_fixed test hz d he hε heq cut ν ha hC herror
  have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg hp
    (mul_nonneg (weight_nonneg d.pos α) (show 0 ≤ image q α x from norm_nonneg _)))
  have hf := metric_fixed test hz ((Top.c q x).M (Top.Z q α x))
  have hmz : 0 ≤ (graph q cut ν).squareM (field q α) x :=
    StripNorm.form_nonneg (metric_fixed test hz) ((Top.c q x).M (Top.Z q α x))
  have hx : (weight m α * image q α x)^2 ≤
      H * ((weight m α)^2 * (graph q cut ν).squareM (field q α) x) := by
    rw [mul_pow,mul_left_comm H]
    exact mul_le_mul_of_nonneg_left hf.reverse (sq_nonneg _)
  have ht : (price L * (1 + 2*C))^2 * H * columnPrice M H ≤
      share N c * (graph q cut ν).fields.m' x := by
    rw [share,div_mul_eq_mul_div,le_div_iff₀ (divisor_pos _),mul_comm _ (divisor N)]
    exact htest
  have hy := young (zero_le_one.trans test.metric) (share_pos N hc).le hd
    (mul_nonneg (sq_nonneg _) hmz) (pool_pos_fixed test hz d cut ν)
    hx (major_sq_fixed test hz d cut ν).le ht
  unfold projectedSingular PressureEnergy.Graph.central
  linarith only [hm,hy]

end MHDFourCusp.MHD.PressureWord.LowerTest
end
