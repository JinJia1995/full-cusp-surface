import MHDFourCusp.LowerPairing
import MHDFourCusp.LowerMatrix

/-!
# Absorption before integration

The negative term left in the estimate for one word compensates
the share of the entire lower order sum used by that word.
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

variable {G L₁ L₂ T : ℝ}

open LowerMatrix (Separation First Threshold)


def Test (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ)
    (G L₁ L₂ M H U A c J₀ T : ℝ) (x : Point) : Prop :=
  let f := (graph q cut ν).fields
  Threshold G L₁ H c J₀ T (f.m x) (f.m' x) (q.J x) ∧
    (level N U A L₂ M H ≤ c * f.m' x ∨ J₀ ≤ q.J x)

def cost (N : ℕ) (M L₁ L₂ U P c J₀ T : ℝ) :=
  sourceCost N U P L₂ J₀ + LowerMatrix.cost M L₁ J₀ T + share N c

def err (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (α : Word) :=
  (graph q cut ν).errors (field q α) (source q α)

def damp (q : Chart) (cut : ℝ → ℝ) (ν c : ℝ) (α : Word) :=
  (graph q cut ν).damping (field q α) c

theorem split_error (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (α : Word) (x : Point) :
    err q cut ν α x =
      sources q cut ν α x + LowerMatrix.defect (graph q cut ν).fields x (Top.Z q α x) := by
  unfold err PressureEnergy.Graph.errors sources LowerMatrix.defect
  have he : Top.Z q α x = (graph q cut ν).Z (field q α) x := rfl
  rw [he]
  ring

theorem small_multiplier (a : Bounds b q cut ν δ c L)
    (hx : ∀ f : Point → Prop, b.On f → f x) :
    |(graph q cut ν).fields.m x| ≤ 1/2 := by
  change |ν * cut (x (some 0))| ≤ 1/2
  rw [abs_mul,abs_of_nonneg a.test]
  have hm := hx _ a.amplitude
  exact (mul_le_mul_of_nonneg_left hm a.test).trans
    (by linarith only [a.small])

variable (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
  (d : Data q N m U x) (l : LowerUniform q.e K N U A) (p : Coefficients q N m P x)
  (hs : Separation q.e K G) (hf : First q.e K D L L₁)
  (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D)
  (a : Bounds b q cut ν δ c L) (hx : ∀ f : Point → Prop, b.On f → f x) (hc : 0 < c)
  (hb : LowerRows.Bounds q x L₂)
  (ht : Test q cut ν N G L₁ L₂ M H U A c J₀ T x)
include g hk d l p hs hf hd a hx hc hb ht

theorem word (ha : α ∈ lower N) :
    (weight m α)^2 * err q cut ν α x ≤
      1/2 * ((weight m α)^2 * damp q cut ν c α x) -
        c/4 * ((weight m α)^2 * yz q cut ν α x) +
        share N c * total q cut ν N m x +
        cost N M L₁ L₂ U P c J₀ T * ρ m * density q N m x := by
  have h₁ := pair g hk d l p ha hc hb (small_multiplier a hx) ht.1.floor
    (mul_nonneg a.test (hx _ a.growing)) ht.2
  have h₂ := LowerMatrix.absorbed d.smooth d.upper hs hf g hk hd a hx hc d.pos d.spacing ht.1 N α
  have h₃ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) (sq_nonneg (weight m α))
  have h₄ : (weight m α)^2 * raw q N α x ≤ density q N m x := by
    rw [square d.pos]
    exact d.column (Recovery.Product.lower_pos ha) (Hierarchy.below ha).le
  have h₅ := Real.rpow_le_rpow_of_exponent_ge d.pos d.small
    (show -(9:ℝ)/10 ≤ -1/2 by norm_num)
  have h₆ := mul_le_mul_of_nonneg_left (mul_le_mul h₅ h₄
    (mul_nonneg (sq_nonneg _) (Hierarchy.raw_pos d.smooth N α))
    (Real.rpow_pos_of_pos d.pos _).le)
    (LowerMatrix.cost_nonneg g.major hf.large ht.1.floor ht.1.nonneg)
  rw [split_error]
  unfold cost damp yz
  unfold pool at h₁
  unfold ρ at h₁ ⊢
  unfold PressureEnergy.Graph.damping at h₃ ⊢
  linarith only [h₁,h₃,h₆]

end MHDFourCusp.MHD.PressureWord.LowerTest
end
