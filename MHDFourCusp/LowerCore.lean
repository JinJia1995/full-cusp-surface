import MHDFourCusp.LowerBudget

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

def divisor (N : ℕ) := 4 * ((lower N).card + (1:ℝ))
def share (N : ℕ) (c : ℝ) := c / divisor N
def level (N : ℕ) (U A L M H : ℝ) :=
  divisor N * ((price L * ratio N U A)^2 * H * columnPrice M H)
def gapCost (L : ℝ) := L * StripNorm.lowerZCost (Fin 2) L

def image (q : Chart) (α : Word) (x : Point) := ‖(Top.c q x).M (Top.Z q α x)‖
def singular (q : Chart) (α : Word) (x : Point) (L : ℝ) :=
  price L * image q α x * (jetNorm q x α + errNorm q x α)

theorem divisor_pos (N : ℕ) : 0 < divisor N := by unfold divisor; positivity

theorem share_pos (N : ℕ) (hc : 0 < c) : 0 < share N c :=
  div_pos hc (divisor_pos _)

theorem share_sum (N : ℕ) (hc : 0 < c) :
    ((lower N).card : ℝ) * share N c ≤ c/4 := by
  rw [share,← mul_div_assoc,div_le_iff₀ (divisor_pos _),divisor]
  linarith

theorem gap_nonneg (h : 1 ≤ L) : 0 ≤ gapCost L := by
  have hL := zero_le_one.trans h
  unfold gapCost StripNorm.lowerZCost
  positivity

theorem image_le (hb : LowerRows.Bounds q x L) (α : Word) :
    image q α x ≤ gapCost L * jetNorm q x α := by
  have hz : ‖Top.Z q α x‖ ≤ StripNorm.lowerZCost (Fin 2) L * jetNorm q x α :=
    (hb.columns (jet α (state q) x) le_rfl).1
  rw [gapCost,mul_assoc]
  exact ((Top.c q x).M.le_opNorm _).trans (mul_le_mul hb.normal hz
    (norm_nonneg _) (zero_le_one.trans hb.one))

variable (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
  (d : Data q N m U x) (l : LowerUniform q.e K N U A)
include g hk d l

theorem central (ha : α ∈ lower N) (hc : 0 < c) (hL : 1 ≤ L)
    (hd : 0 ≤ (graph q cut ν).fields.m' x)
    (he : level N U A L M H ≤ c * (graph q cut ν).fields.m' x) :
    (weight m α)^2 * singular q α x L ≤
      1/4 * ((weight m α)^2 * (graph q cut ν).central (field q α) x) +
        share N c * pool q cut ν N m x := by
  have hp := LowerRows.price_nonneg hL
  have hs := together g hk d l cut ν ha
  have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg hp
    (mul_nonneg (weight_nonneg d.pos α) (show 0 ≤ image q α x from norm_nonneg _)))
  have hx : (weight m α * image q α x)^2 ≤
      H * ((weight m α)^2 * (graph q cut ν).squareM (field q α) x) := by
    rw [mul_pow,mul_left_comm H]
    exact mul_le_mul_of_nonneg_left (LowerRows.mz_sq g hk cut ν α) (sq_nonneg _)
  have ht : (price L * ratio N U A)^2 * H * columnPrice M H ≤
      share N c * (graph q cut ν).fields.m' x := by
    rw [share,div_mul_eq_mul_div,le_div_iff₀ (divisor_pos _),mul_comm _ (divisor N)]
    exact he
  have hy := young (zero_le_one.trans g.metric) (share_pos N hc).le hd
    (mul_nonneg (sq_nonneg _) (mz_nonneg g hk cut ν α)) (pool_pos g hk d cut ν)
    hx (major_sq g hk d cut ν).le ht
  unfold singular PressureEnergy.Graph.central
  linarith only [hm,hy]

end MHDFourCusp.MHD.PressureWord.LowerTest
end
