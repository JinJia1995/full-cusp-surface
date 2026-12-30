import MHDFourCusp.LowerCore

/-!
# The unweighted and the spacing weighted sources together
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

open LowerRows (price)
open Recovery.Product (rowCost)

def sourceCost (N : ℕ) (U P L J₀ : ℝ) :=
  (price L + price L * gapCost L / J₀) * (3 + rowCost N U P)

def sources (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (α : Word) (x : Point) :=
  let f := graph q cut ν
  f.sourceZ (field q α) x (source q α x) + f.sourceY (field q α) x (source q α x) +
    f.errorY (field q α) x

theorem row_nonneg (N : ℕ) (hu : 0 ≤ U) (hp : 0 ≤ P) : 0 ≤ 3 + rowCost N U P := by
  unfold rowCost Recovery.Product.nonlinearCost
  positivity

theorem source_nonneg (N : ℕ) (hu : 0 ≤ U) (hp : 0 ≤ P) (hL : 1 ≤ L) (hj : 0 < J₀) :
    0 ≤ sourceCost N U P L J₀ := by
  have h := LowerRows.price_nonneg hL
  exact mul_nonneg (add_nonneg h (div_nonneg (mul_nonneg h (gap_nonneg hL)) hj.le))
    (row_nonneg N hu hp)

variable (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
  (d : Data q N m U x) (l : LowerUniform q.e K N U A) (p : Coefficients q N m P x)
include g hk d l p

theorem pair (ha : α ∈ lower N) (hc : 0 < c) (hb : LowerRows.Bounds q x L)
    (hm : |(graph q cut ν).fields.m x| ≤ 1/2) (hj : 0 < J₀)
    (hd : 0 ≤ (graph q cut ν).fields.m' x)
    (he : level N U A L M H ≤ c * (graph q cut ν).fields.m' x ∨ J₀ ≤ q.J x) :
    (weight m α)^2 * sources q cut ν α x ≤
      1/4 * ((weight m α)^2 * (graph q cut ν).central (field q α) x) +
        share N c * pool q cut ν N m x +
        sourceCost N U P L J₀ * ρ m * density q N m x := by
  let V := (3 + rowCost N U P) * ρ m * density q N m x
  let F := price L * gapCost L / J₀
  have hL := LowerRows.price_nonneg hb.one
  have hr := regular d p ha
  have hv : 0 ≤ V :=
    mul_nonneg (mul_nonneg (row_nonneg N d.nonneg p.pos)
      (zero_le_one.trans (rho_one d.pos d.small))) d.density_nonneg
  have hf : 0 ≤ F := div_nonneg (mul_nonneg hL (gap_nonneg hb.one)) hj.le
  have h₁ : (weight m α)^2 * singular q α x L ≤
      1/4 * ((weight m α)^2 * (graph q cut ν).central (field q α) x) +
        share N c * pool q cut ν N m x + F * V := by
    rcases he with hh|hh
    · exact (central g hk d l ha hc hb.one hd hh).trans
        (le_add_of_nonneg_right (mul_nonneg hf hv))
    · have he' := exterior hj hh hL (norm_nonneg _) (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (gap_nonneg hb.one) (image_le hb α) hr
      have hz : 0 ≤ (graph q cut ν).central (field q α) x :=
        mul_nonneg hd (mz_nonneg g hk cut ν α)
      exact he'.trans (le_add_of_nonneg_left (add_nonneg
        (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hz))
        (mul_nonneg (share_pos N hc).le (pool_pos g hk d cut ν))))
  have h₂ := mul_le_mul_of_nonneg_left hr hL
  have h₃ := mul_le_mul_of_nonneg_left ((le_abs_self (sources q cut ν α x)).trans
    (LowerRows.estimate d.smooth hb hm α)) (sq_nonneg (weight m α))
  unfold sourceCost
  unfold F V singular at h₁
  unfold jetNorm errNorm at h₁ h₂
  unfold nextNorm at h₂
  unfold image at h₁
  linarith only [h₁,h₂,h₃]

end MHDFourCusp.MHD.PressureWord.LowerTest
end
