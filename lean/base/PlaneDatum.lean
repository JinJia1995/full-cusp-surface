import ConeBox

/-!
# The state label on a plane simple wave

The relation between the initial profile and its speed is needed on
the whole line. We identify the chosen simple eigenspace only near
the first compression. The sign of the speed derivative fixes the
orientation of the normalized eigenvector.
-/
namespace Cusp.SimpleWave
open Set Filter Normal
open scoped Topology ContDiff
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

def stateLabel (b : Symbols ι E) (f : ℝ → E) (x₀ x : ℝ) := b.ℓ (f x - f x₀)

structure Datum [Fintype ι] (b : Symbols ι E) (A : E → E →L[ℝ] E)
    (f : ℝ → E) (w : ℝ → ℝ) (x₀ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  speed : ContDiff ℝ ∞ w
  wave : ∀ x, A (f x) (deriv f x) = w x • deriv f x
  compression : Plane.Compression w x₀
  selected : ∀ᶠ x in 𝓝 x₀, w x = b.Λ (f x,0)
  simple : ∀ᶠ x in 𝓝 x₀, ∀ v, A (f x) v = w x • v → ∃ q : ℝ, v = q • b.R (f x,0)
  normalized : ∀ᶠ x in 𝓝 x₀, b.ℓ (b.R (f x,0)) = 1
  diff : DifferentiableAt ℝ b.Λ (f x₀,0)
  oriented : fderiv ℝ b.Λ (f x₀,0) (b.R (f x₀,0),0) < 0

theorem label_derivative (b : Symbols ι E) (hf : ContDiff ℝ ∞ f) (x₀ x : ℝ) :
    deriv (stateLabel b f x₀) x = b.ℓ (deriv f x) :=
  (b.ℓ.hasFDerivAt.comp_hasDerivAt x
    (((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt.sub_const (f x₀))).deriv

variable [Fintype ι] (p : Datum b A f w x₀)
include p

theorem Datum.tangent :
    ∀ᶠ x in 𝓝 x₀, deriv f x = deriv (stateLabel b f x₀) x • b.R (f x,0) := by
  filter_upwards [p.simple,p.normalized] with x hs hn
  obtain ⟨q,eq⟩ := hs (deriv f x) (p.wave x)
  rw [label_derivative b p.smooth,eq,map_smul,hn,smul_eq_mul,mul_one]

theorem Datum.speed_factor :
    deriv w x₀ = deriv (stateLabel b f x₀) x₀ *
      fderiv ℝ b.Λ (f x₀,0) (b.R (f x₀,0),0) := by
  have d := ((contDiff_infty_iff_deriv.mp p.smooth).1 x₀).hasDerivAt.prodMk
    (hasDerivAt_const x₀ (0 : ι → ℝ))
  have h : HasDerivAt w (fderiv ℝ b.Λ (f x₀,0) (deriv f x₀,0)) x₀ :=
    (p.diff.hasFDerivAt.comp_hasDerivAt x₀ d).congr_of_eventuallyEq p.selected
  have eq : (deriv f x₀,(0 : ι → ℝ)) =
      deriv (stateLabel b f x₀) x₀ • (b.R (f x₀,0),0) := by
    exact Prod.ext p.tangent.self_of_nhds (smul_zero _).symm
  rw [h.deriv,eq,map_smul,smul_eq_mul]

theorem Datum.label_pos : 0 < deriv (stateLabel b f x₀) x₀ := by
  by_contra! bad
  have n := p.compression.negative
  rw [p.speed_factor] at n
  exact (not_le.mpr n) (mul_nonneg_of_nonpos_of_nonpos bad p.oriented.le)

theorem Datum.in_level {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (center : ξ 0 = x₀)
    (inv : ∀ᶠ a in 𝓝 (0:ℝ), stateLabel b f x₀ (ξ a) = a ∧
      deriv ξ a = 1 / deriv (stateLabel b f x₀) (ξ a) ∧ 0 < deriv ξ a) :
    ∀ᶠ a in 𝓝 (0:ℝ), stateLabel b f x₀ (ξ a) = a ∧
      0 < deriv ξ a ∧ deriv (f ∘ ξ) a = b.R (f (ξ a),0) ∧ w (ξ a) = b.Λ (f (ξ a),0) := by
  have h : Tendsto ξ (𝓝 0) (𝓝 x₀) := center ▸ hξ.continuous.tendsto 0
  filter_upwards [inv,h.eventually p.tangent,h.eventually p.selected] with a hi ht hs
  refine ⟨hi.1,hi.2.2,?_,hs⟩
  have hf := ((contDiff_infty_iff_deriv.mp p.smooth).1 (ξ a)).hasDerivAt
  have dg := ((contDiff_infty_iff_deriv.mp hξ).1 a).hasDerivAt
  have nonzero : deriv (stateLabel b f x₀) (ξ a) ≠ 0 := by
    intro zero
    exact hi.2.2.ne' (by rw [hi.2.1,zero,div_zero])
  rw [(hf.scomp a dg).deriv,ht,smul_smul,hi.2.1,div_mul_cancel₀ _ nonzero,one_smul]

/-- One fixed scale works for all labels in a sufficiently short interval. -/
theorem Datum.compression_band {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (center : ξ 0 = x₀) (pos : 0 < deriv ξ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝 (0:ℝ),
      c + c/50 ≤ -deriv (w ∘ ξ) a ∧
      -deriv (w ∘ ξ) a ≤ (1+1/20)*c - c/50 := by
  have neg : deriv (w ∘ ξ) 0 < 0 := by
    rw [((p.compression.d₁ (ξ 0)).hasDerivAt.comp 0
      ((contDiff_infty_iff_deriv.mp hξ).1 0).hasDerivAt).deriv,center]
    exact mul_neg_of_neg_of_pos p.compression.negative pos
  let c := -deriv (w ∘ ξ) 0 * 40 / 41
  have low : c + c/50 < -deriv (w ∘ ξ) 0 := by unfold c; linarith
  have high : -deriv (w ∘ ξ) 0 < (1+1/20)*c - c/50 := by unfold c; linarith
  have hc : Continuous (fun a => -deriv (w ∘ ξ) a) :=
    ((p.speed.comp hξ).continuous_deriv (by simp)).neg
  refine ⟨c,by unfold c; linarith,?_⟩
  filter_upwards [(hc.tendsto 0).eventually (lt_mem_nhds low),
    (hc.tendsto 0).eventually (gt_mem_nhds high)] with a ha hb
  exact ⟨le_of_lt ha,le_of_lt hb⟩

end
end Cusp.SimpleWave
