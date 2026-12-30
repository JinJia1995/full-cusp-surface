import MHDFourCusp.LowerMatrixColumn

/-!
# Normal matrix terms in the lower pressure energies

For each word, one quarter of the actual graph damping suffices.
The remaining density is multiplied by μ^(-1/2). The constants
are fixed before choosing a pressure chart and do not depend on μ.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)

variable {K : Set Q} {M H G c j₀ T μ D S δ : ℝ} {b : Box}

theorem amplitude (a : Bounds b q cut ν δ c S)
    (hx : ∀ f : Point → Prop, b.On f → f x) :
    |(graph q cut ν).fields.m x| ≤ 1 := by
  change |ν * cut (x (some 0))| ≤ 1
  rw [abs_mul,abs_of_nonneg a.test]
  have hm := hx _ a.amplitude
  exact (mul_le_mul_of_nonneg_left hm a.test).trans (by linarith only [a.small])

theorem absorbed (h : Smooth q x) (hu : q.J x ≤ 1)
    (hs : Separation q.e K G) (hf : First q.e K D S L)
    (g : StripNorm.UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
    (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D)
    (a : Bounds b q cut ν δ c S) (hx : ∀ f : Point → Prop, b.On f → f x)
    (hc : 0 < c) (hp : 0 < μ) (hi : μ ≤ q.J x)
    (ht : Threshold G L H c j₀ T ((graph q cut ν).fields.m x)
      ((graph q cut ν).fields.m' x) (q.J x))
    (N : ℕ) (α : Word) :
    |defect (graph q cut ν).fields x (Top.Z q α x)| ≤
      1/4 * (graph q cut ν).damping (field q α) c x +
        cost M L j₀ T * μ ^ (-(1:ℝ)/2) * Hierarchy.raw q N α x :=
  estimate h hu hs g hk (hf.bound rfl h hk hd (hx _ a.compression).gradient)
    hc hp hi (amplitude a hx) (mul_nonneg a.test (hx _ a.growing)) ht N α

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
