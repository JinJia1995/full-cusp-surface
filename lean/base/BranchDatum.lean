import CartesianCusp

/-!
# Selecting a simple characteristic along a plane wave

Near the point of strongest compression the label of the tangent
is nonzero. Dividing by this label gives a normalized eigenvector.
Local uniqueness of the normalized pair then identifies the wave
speed. Differentiating this identity fixes the orientation.
-/
namespace Cusp.Branch
open Filter
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem selected (A : E → E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ)
    (g : E × (Fin n → ℝ) → E × ℝ) (f : ℝ → E) (w : ℝ → ℝ) (x₀ : ℝ)
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    (wave : ∀ x, A (f x) (deriv f x) = w x • deriv f x)
    (unit : ℓ (deriv f x₀) = 1)
    (unique : ∀ᶠ z in 𝓝 ((f x₀,(0 : Fin n → ℝ)),deriv f x₀,w x₀),
      z.1.2 = 0 → A z.1.1 z.2.1 = z.2.2 • z.2.1 → ℓ z.2.1 = 1 → z.2 = g z.1) :
    ∀ᶠ x in 𝓝 x₀, w x = (g (f x,0)).2 := by
  let v := fun x => (ℓ (deriv f x))⁻¹ • deriv f x
  have df : ContinuousAt (deriv f) x₀ := (contDiff_infty_iff_deriv.mp hf).2.continuous.continuousAt
  have label : ContinuousAt (fun x => ℓ (deriv f x)) x₀ := ℓ.continuous.continuousAt.comp df
  have nz : ℓ (deriv f x₀) ≠ 0 := unit.trans_ne one_ne_zero
  have dv : ContinuousAt v x₀ := (label.inv₀ nz).smul df
  have center : v x₀ = deriv f x₀ := by simp only [v,unit,inv_one,one_smul]
  have pair : Tendsto (fun x => ((f x,(0 : Fin n → ℝ)),v x,w x)) (𝓝 x₀)
      (𝓝 ((f x₀,0),deriv f x₀,w x₀)) := by
    rw [← center]
    exact ((hf.continuous.tendsto x₀).prodMk_nhds tendsto_const_nhds).prodMk_nhds
      (dv.tendsto.prodMk_nhds (hw.continuous.tendsto x₀))
  filter_upwards [pair.eventually unique,label.eventually_ne nz] with x hx hn
  have eig : A (f x) (v x) = w x • v x := by
    unfold v
    rw [map_smul,wave,smul_comm]
  have normalized : ℓ (v x) = 1 := by
    unfold v
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn]
  exact congrArg Prod.snd (hx rfl eig normalized)

theorem datum_plane (b : Normal.Symbols (Fin n) E) (A : E → E →L[ℝ] E)
    (f : ℝ → E) (w : ℝ → ℝ) (x₀ : ℝ)
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    (wave : ∀ x, A (f x) (deriv f x) = w x • deriv f x)
    (comp : Plane.Compression w x₀) (unit : b.ℓ (deriv f x₀) = 1)
    (base : b.R (f x₀,0) = deriv f x₀)
    (diff : DifferentiableAt ℝ b.Λ (f x₀,0))
    (spec : ∀ᶠ p in 𝓝 (f x₀,(0 : Fin n → ℝ)), p.2 = 0 →
      b.ℓ (b.R p) = 1 ∧ ∀ v, A p.1 v = b.Λ p • v → ∃ r : ℝ, v = r • b.R p)
    (sel : ∀ᶠ x in 𝓝 x₀, w x = b.Λ (f x,0)) : SimpleWave.Datum b A f w x₀ := by
  have plane : Tendsto (fun x => (f x,(0 : Fin n → ℝ))) (𝓝 x₀) (𝓝 (f x₀,0)) :=
    (hf.continuous.tendsto x₀).prodMk_nhds tendsto_const_nhds
  refine ⟨hf,hw,wave,comp,sel,?_,?_,diff,?_⟩
  · filter_upwards [plane.eventually spec,sel] with x hx hs
    rw [hs]
    exact (hx rfl).2
  · filter_upwards [plane.eventually spec] with x hx
    exact (hx rfl).1
  · have tangent := ((contDiff_infty_iff_deriv.mp hf).1 x₀).hasDerivAt.prodMk
      (hasDerivAt_const x₀ (0 : Fin n → ℝ))
    have chain : HasDerivAt w (fderiv ℝ b.Λ (f x₀,0) (deriv f x₀,0)) x₀ :=
      (diff.hasFDerivAt.comp_hasDerivAt x₀ tangent).congr_of_eventuallyEq sel
    have direction : b.R (f x₀,0) = (b.ℓ (deriv f x₀))⁻¹ • deriv f x₀ := by
      rw [unit,inv_one,one_smul,base]
    rw [direction,unit,inv_one,one_smul,← chain.deriv]
    exact comp.negative

end Cusp.Branch
