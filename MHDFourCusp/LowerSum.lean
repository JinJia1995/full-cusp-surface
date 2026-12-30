import MHDFourCusp.LowerPoint
import MHDFourCusp.PressureVolume
import MHDFourCusp.LowerRowUniform

/-!
# Returning the lower order compression

For one word we paid a fraction of the sum over all words. On summing,
the total of these fractions is at most a quarter. Half of the full
damping remains on the left side of the energy inequality.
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


def aggregate (N : ℕ) (m : ℝ) (f : Word → Point → ℝ) (x : Point) :=
  ∑ α ∈ lower N, (weight m α)^2 * f α x

def fee (N : ℕ) (M L₁ L₂ U P c J₀ T : ℝ) :=
  ((lower N).card : ℝ) * cost N M L₁ L₂ U P c J₀ T

theorem fee_nonneg (N : ℕ) (hM : 1 ≤ M) (hl : 1 ≤ L₁) (hk : 1 ≤ L₂)
    (hu : 0 ≤ U) (hp : 0 ≤ P) (hc : 0 < c) (hj : 0 < J₀) (ht : 0 ≤ T) :
    0 ≤ fee N M L₁ L₂ U P c J₀ T :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg
    (source_nonneg _ hu hp hk hj) (LowerMatrix.cost_nonneg hM hl hj ht)) (share_pos N hc).le)

variable (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
  (d : Data q N m U x) (l : LowerUniform q.e K N U A) (p : Coefficients q N m P x)
  (hs : Separation q.e K G) (hf : First q.e K D L L₁)
  (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D)
  (a : Bounds b q cut ν δ c L) (hx : ∀ f : Point → Prop, b.On f → f x) (hc : 0 < c)
  (hb : LowerRows.Bounds q x L₂)
  (ht : Test q cut ν N G L₁ L₂ M H U A c J₀ T x)
include g hk d l p hs hf hd a hx hc hb ht


theorem sum :
    aggregate N m (err q cut ν) x ≤
      1/2 * aggregate N m (damp q cut ν c) x +
        fee N M L₁ L₂ U P c J₀ T * ρ m * density q N m x := by
  have he := Finset.sum_le_sum (s := lower N)
    (fun α ha => word g hk d l p hs hf hd a hx hc hb ht (α := α) ha)
  have hv := mul_le_mul_of_nonneg_right (share_sum N hc) (total_nonneg g hk cut ν N m)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at he
  unfold aggregate fee
  unfold total at he hv
  linarith only [he,hv]

end MHDFourCusp.MHD.PressureWord.LowerTest
end
