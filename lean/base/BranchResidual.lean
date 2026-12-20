import CartesianCusp

/-!
# The normalized eigenpair equation

The parameter, eigenvector and speed are grouped into a single point.
The last scalar equation fixes the scale of the vector. At a zero of
the residual, subtracting a suitable multiple of that vector puts any
other eigenvector in the kernel of the normalization functional.
Injectivity of the derivative in the last two variables then gives
a one-dimensional eigenspace.
-/
namespace Cusp.Branch
open scoped ContDiff

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def residual (L : P → E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (x : P × E × ℝ) : E × ℝ :=
  (L x.1 x.2.1 - x.2.2 • x.2.1, ℓ x.2.1 - 1)

theorem residual_smooth (L : P → E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (x : P × E × ℝ)
    (h : ContDiffAt ℝ ∞ L x.1) : ContDiffAt ℝ ∞ (residual L ℓ) x := by
  have dx : ContDiffAt ℝ ∞ (fun z => z) x := contDiffAt_id
  have u := dx.snd.fst
  have speed := dx.snd.snd
  have first := ((h.comp x dx.fst).clm_apply u).sub (speed.smul u)
  have last := (ℓ.contDiff.contDiffAt.comp x u).sub (contDiffAt_const (c := (1 : ℝ)))
  exact first.prodMk last

theorem residual_deriv (L : P → E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (x : P × E × ℝ)
    (h : ContDiffAt ℝ ∞ L x.1) (v : E × ℝ) :
    fderiv ℝ (residual L ℓ) x (0, v) =
      (L x.1 v.1 - x.2.2 • v.1 - v.2 • x.2.1, ℓ v.1) := by
  have dx := hasFDerivAt_id (𝕜 := ℝ) x
  have u := dx.snd.fst
  have speed := dx.snd.snd
  have dL := (h.differentiableAt (by simp)).hasFDerivAt.comp x dx.fst
  have first := (dL.clm_apply u).sub (speed.smul u)
  have last := (ℓ.hasFDerivAt.comp x u).sub_const 1
  have value := DFunLike.congr_fun (first.prodMk last).fderiv (0, v)
  refine value.trans ?_
  simp [sub_sub]

theorem residual_kernel (L : P → E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (x : P × E × ℝ)
    (h : ContDiffAt ℝ ∞ L x.1) (zero : residual L ℓ x = 0)
    (inj : ∀ v : E × ℝ, fderiv ℝ (residual L ℓ) x (0, v) = 0 → v = 0) :
    LinearMap.ker (L x.1 - x.2.2 • ContinuousLinearMap.id ℝ E).toLinearMap =
      Submodule.span ℝ ({x.2.1} : Set E) := by
  let A := L x.1 - x.2.2 • ContinuousLinearMap.id ℝ E
  have null : A x.2.1 = 0 := congrArg Prod.fst zero
  have label : ℓ x.2.1 = 1 := sub_eq_zero.mp (congrArg Prod.snd zero)
  apply Submodule.ext
  intro w
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change A w = 0 ↔ ∃ q : ℝ, q • x.2.1 = w
  constructor
  · intro hw
    let z := w - ℓ w • x.2.1
    have hz : A z = 0 := by
      unfold z
      rw [map_sub, map_smul, hw, null, smul_zero, sub_zero]
    have hℓ : ℓ z = 0 := by
      unfold z
      rw [map_sub, map_smul, label, smul_eq_mul, mul_one, sub_self]
    have vanish : (z, (0 : ℝ)) = 0 := by
      apply inj
      rw [residual_deriv L ℓ x h]
      change (A z - (0 : ℝ) • x.2.1, ℓ z) = 0
      rw [hz, hℓ, zero_smul, sub_zero]
      rfl
    exact ⟨ℓ w, (sub_eq_zero.mp (show z = 0 from congrArg Prod.fst vanish)).symm⟩
  · rintro ⟨q, rfl⟩
    rw [map_smul, null, smul_zero]

end Cusp.Branch
