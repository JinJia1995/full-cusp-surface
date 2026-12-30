import MHDFourCusp.LowerMatrixPrepared

/-!
# Size of the remaining coefficient on the last strip

The exterior lower bound is of order ε⁴. The coefficient of the
weighted density is therefore bounded by a fixed multiple of ε⁻⁴.
The derivative of the multiplier alone costs only ε⁻¹.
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


variable {G H κ Λ ν₀ Δ ε c η S M : ℝ}

theorem rate_scaled (he : 0 < ε) (hu : ε ≤ 1) (hl : 0 ≤ L)
    (hη : 0 < η) (hν : 0 ≤ ν₀) :
    rate L (η*ε^4) (ν₀/ε) ≤ rate L η ν₀ / ε^4 := by
  have h₃ := pow_le_one₀ he.le hu (n := 3)
  have h₄ := pow_le_one₀ he.le hu (n := 4)
  have h₁ : L/(η*ε^4)*ε^4 = L/η := by field_simp; ring
  have h₂ : (2+ν₀/ε)*ε^4 ≤ 2+ν₀ := by
    rw [add_mul,show ν₀/ε*ε^4 = ν₀*ε^3 by field_simp; ring]
    linarith only [h₄,mul_le_mul_of_nonneg_left h₃ hν]
  rw [le_div_iff₀ (pow_pos he 4)]
  unfold rate
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*L^3 by positivity),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*L^2 by positivity)]

theorem cost_scaled (he : 0 < ε) (hu : ε ≤ 1) (hl : 1 ≤ L)
    (hη : 0 < η) (hν : 0 ≤ ν₀) (hM : 1 ≤ M) :
    cost M L (η*ε^4) (ν₀/ε) ≤ cost M L η ν₀ / ε^4 := by
  rw [cost,cost,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (rate_scaled he hu (zero_le_one.trans hl) hη hν)
    (zero_le_one.trans (StripNorm.columnCost_one hM))

open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open Top (Tube)

variable {K : Set Q} {D δ μ : ℝ} {b : Box}

theorem scaled (h : Smooth q x) (hu : q.J x ≤ 1)
    (hs : Separation q.e K G) (hf : First q.e K D S L)
    (g : StripNorm.UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
    (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D)
    (a : Bounds b q cut ν δ c S) (hx : ∀ f : Point → Prop, b.On f → f x)
    (hc : 0 < c) (hp : 0 < μ) (hi : μ ≤ q.J x)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hη : 0 < η) (hν : 0 ≤ ν₀)
    (z : Prepared b q cut ν G L H c Λ (η*ε^4) (ν₀/ε))
    (N : ℕ) (α : Word) :
    |defect (graph q cut ν).fields x (Top.Z q α x)| ≤
      1/4 * (graph q cut ν).damping (field q α) c x +
        cost M L η ν₀ / ε^4 * μ ^ (-(1:ℝ)/2) * Hierarchy.raw q N α x := by
  refine (absorbed h hu hs hf g hk hd a hx hc hp hi (hx _ z.threshold) N α).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_scaled he he₁ hf.large hη hν g.major)
      (Real.rpow_pos_of_pos hp _).le) (Hierarchy.raw_pos h N α))

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
