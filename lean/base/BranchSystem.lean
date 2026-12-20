import CartesianCusp

/-!
# Assumptions on the physical system and the plane simple wave

Only the longitudinal symbol at one state enters the simplicity condition.
The tangent to the initial curve fixes the scale of the eigenvector.
The sign and size of the derivative of the selected speed will follow from
the minimum of w'. The transverse matrices have no spectral hypotheses.
-/
namespace Cusp.Branch
open Set Filter
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Symmetric (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (B : E → LocalEnergy.Form E) (Ω : Set E) : Prop where
  domain : IsOpen Ω
  metric : ∀ u ∈ Ω, ContDiffAt ℝ 1 B u
  positive : ∀ u ∈ Ω, ∀ v, v ≠ 0 → 0 < B u v v
  symmetry : ∀ u ∈ Ω, ∀ v w, B u v w = B u w v
  longitudinal : ∀ u ∈ Ω, ContDiffAt ℝ ∞ A u
  transverse : ∀ i, ∀ u ∈ Ω, ContDiffAt ℝ ∞ (D i) u
  adjA : ∀ u ∈ Ω, ∀ v w, B u (A u v) w = B u v (A u w)
  adjD : ∀ i, ∀ u ∈ Ω, ∀ v w, B u (D i u v) w = B u v (D i u w)

structure Profile (A : E → E →L[ℝ] E) (f : ℝ → E) (w : ℝ → ℝ)
    (x₀ : ℝ) (Ω : Set E) : Prop where
  smooth : ContDiff ℝ ∞ f
  speed : ContDiff ℝ ∞ w
  wave : ∀ x, A (f x) (deriv f x) = w x • deriv f x
  negative : deriv w x₀ < 0
  strict : ∀ x, x ≠ x₀ → deriv w x₀ < deriv w x
  cubic : 0 < deriv (deriv (deriv w)) x₀
  tangent : deriv f x₀ ≠ 0
  simple : ∀ v, A (f x₀) v = w x₀ • v → ∃ a : ℝ, v = a • deriv f x₀
  tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0
  stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y
  inside : ∀ x, ∀ a ∈ Icc (0 : ℝ) 1, f x₀ + a • (f x - f x₀) ∈ Ω

variable {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

theorem Profile.range (h : Profile A f w x₀ Ω) (x : ℝ) : f x ∈ Ω := by
  simpa only [one_smul,add_sub_cancel] using h.inside x 1 ⟨zero_le_one,le_rfl⟩

theorem Profile.compression (h : Profile A f w x₀ Ω) : Plane.Compression w x₀ := by
  obtain ⟨d₁,c₁⟩ := contDiff_infty_iff_deriv.mp h.speed
  obtain ⟨d₂,c₂⟩ := contDiff_infty_iff_deriv.mp c₁
  exact ⟨d₁,d₂,(contDiff_infty_iff_deriv.mp c₂).1 x₀,h.negative,h.strict,h.cubic⟩

def pencil (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (p : E × (Fin n → ℝ)) : E →L[ℝ] E :=
  A p.1 - ∑ i, p.2 i • D i p.1

theorem pencil_plane (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (u : E) : pencil A D (u,0) = A u := by simp [pencil]

theorem Symmetric.pencil_smooth (sys : Symmetric A D B Ω) (p : E × (Fin n → ℝ))
    (hu : p.1 ∈ Ω) : ContDiffAt ℝ ∞ (pencil A D) p := by
  exact ((sys.longitudinal p.1 hu).comp p contDiffAt_fst).sub (ContDiffAt.sum fun i _ =>
    (((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.comp
      contDiff_snd).contDiffAt.smul ((sys.transverse i p.1 hu).comp p contDiffAt_fst)))

end
end Cusp.Branch
