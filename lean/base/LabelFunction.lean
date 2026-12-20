import LabelProfile
import PhysicalRates

/-!
# The multiplier as a function on the chart

A linear label is constant on every time line. Its derivative in the
label direction is one. Scaling the primitive by ν gives exactly the
function used in the low order energy.
-/
namespace Cusp.StripNorm
open Chain
open scoped Topology ContDiff
noncomputable section

variable {D κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {ν δ : ℝ}

structure LabelWeight (e : κ → D) (t a : κ) (π : D →L[ℝ] ℝ) (a₀ ν δ : ℝ)
    (η : D → ℝ) : Prop where
  smooth : ContDiff ℝ 1 η
  fixed : ∀ x s, η (FromGraph.line x (e t) s) = η x
  size : ∀ x, |η x| ≤ 2*ν*δ
  scaled : ∀ x, |η x / ν| ≤ 2*δ
  sign : ∀ x, 0 ≤ directional e a η x / ν
  slope : ∀ x, |directional e a η x / ν| ≤ 1
  unit : ∀ x, |π x - a₀| ≤ δ → directional e a η x / ν = 1

theorem label_weight (π : D →L[ℝ] ℝ) (a₀ : ℝ)
    (ht : π (e t) = 0) (ha : π (e a) = 1) (hv : 0 < ν) (hd : 0 < δ) :
    ∃ η : D → ℝ, LabelWeight e t a π a₀ ν δ η := by
  obtain ⟨profile,hprofile,hb,hl,hu,hone⟩ := label_profile hd
  let η : D → ℝ := fun x => ν * profile (π x - a₀)
  have hs : ContDiff ℝ 1 η :=
    contDiff_const.mul (hprofile.comp (π.contDiff.sub contDiff_const))
  have eq (x : D) : directional e a η x / ν = deriv profile (π x - a₀) := by
    have hder := FromGraph.along e a (hs.differentiable le_rfl x)
    have hline : η ∘ FromGraph.line x (e a) = fun s => ν * profile (π x - a₀ + s) := by
      funext s
      simp only [Function.comp_apply, η, FromGraph.line, map_add, map_smul, ha,
        smul_eq_mul, mul_one]
      rw [show π x + s - a₀ = π x - a₀ + s by ring]
    have hprofile' := (hprofile.differentiable le_rfl (π x - a₀)).hasDerivAt
    have h₁ : HasDerivAt (fun s => π x - a₀ + s) 1 0 :=
      (hasDerivAt_id' (0:ℝ)).const_add _
    have h₂ := hprofile'.comp_of_eq (0:ℝ) h₁ (add_zero _).symm
    rw [hline] at hder
    have hd' : directional e a η x = ν * (deriv profile (π x - a₀) * 1) :=
      hder.unique (h₂.const_mul ν)
    rw [hd', mul_one, mul_div_cancel_left₀ _ hv.ne']
  refine ⟨η,hs,?_,?_,?_,?_,?_,?_⟩
  · intro x s
    simp [η, FromGraph.line, ht]
  · intro x
    rw [show η x = ν * profile (π x - a₀) from rfl, abs_mul, abs_of_pos hv]
    exact (mul_le_mul_of_nonneg_left (hb _) hv.le).trans_eq (by ring)
  · intro x
    rw [show η x = ν * profile (π x - a₀) from rfl, mul_div_cancel_left₀ _ hv.ne']
    exact hb _
  · intro x
    rw [eq]
    exact hl _
  · intro x
    rw [eq, abs_of_nonneg (hl _)]
    exact hu _
  · intro x hx
    rw [eq]
    exact hone _ hx

end
end Cusp.StripNorm
