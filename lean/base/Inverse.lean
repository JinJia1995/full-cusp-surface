import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The projected normal matrix

Sections 5 and 8 use the fixed label hyperplane ker ℓ even though the
polarization R varies. The bilinear form is the symmetrizer at one state.
All quantitative estimates below use the norm of the ambient normed space.
-/

namespace Cusp.Inverse

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Simplicity fixes the kernel of M. The row ℓ need not be the covector
obtained by pairing with R. -/
structure Normal (ℓ : V →ₗ[ℝ] ℝ) (R : V) (M : V →ₗ[ℝ] V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  normalized : ℓ R = 1
  symmetric : ∀ u v, B u v = B v u
  positive : ∀ v : V, v ≠ 0 → 0 < B v v
  adjoint : ∀ u v, B (M u) v = B u (M v)
  kernel : LinearMap.ker M = Submodule.span ℝ ({R} : Set V)

/-- Oblique projection along the polarization. -/
def project (ℓ : V →ₗ[ℝ] ℝ) (R : V) : V →ₗ[ℝ] V :=
  LinearMap.id - ℓ.smulRight R

variable {ℓ : V →ₗ[ℝ] ℝ} {R : V} {M : V →ₗ[ℝ] V} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

theorem project_apply (v : V) : project ℓ R v = v - ℓ v • R := rfl

theorem project_mem (h : ℓ R = 1) (v : V) : project ℓ R v ∈ LinearMap.ker ℓ := by
  rw [LinearMap.mem_ker, project_apply, map_sub, map_smul, h, smul_eq_mul, mul_one, sub_self]

theorem project_polarization (h : ℓ R = 1) : project ℓ R R = 0 := by
  rw [project_apply, h, one_smul, sub_self]

theorem project_fixed {v : V} (hv : ℓ v = 0) : project ℓ R v = v := by
  rw [project_apply, hv, zero_smul, sub_zero]

/-- The endomorphism used to recover one normal derivative. -/
def restricted (ℓ : V →ₗ[ℝ] ℝ) (R : V) (M : V →ₗ[ℝ] V) (h : ℓ R = 1) :
    LinearMap.ker ℓ →ₗ[ℝ] LinearMap.ker ℓ :=
  ((project ℓ R).comp M).restrict (fun v _ => project_mem h (M v))

theorem restricted_apply (h : ℓ R = 1) (v : LinearMap.ker ℓ) :
    (restricted ℓ R M h v : V) = project ℓ R (M v) := rfl

theorem Normal.annihilates (h : Normal ℓ R M B) : M R = 0 := by
  rw [← LinearMap.mem_ker, h.kernel]
  exact Submodule.mem_span_singleton_self R

/-- A vector in the range of M which lies on the line of R has to vanish. -/
theorem Normal.project_zero (h : Normal ℓ R M B) {v : V}
    (hp : project ℓ R (M v) = 0) : M v = 0 := by
  have hn : R ≠ 0 := by
    intro hr
    have h₁ := h.normalized
    rw [hr, map_zero] at h₁
    exact zero_ne_one h₁
  have ho : B R (M v) = 0 := by
    rw [← h.adjoint, h.annihilates, map_zero, LinearMap.zero_apply]
  have he : M v = ℓ (M v) • R := sub_eq_zero.mp hp
  rw [he, map_smul, smul_eq_mul] at ho
  have hzero := (mul_eq_zero.mp ho).resolve_right (h.positive R hn).ne'
  exact he.trans (by rw [hzero, zero_smul])

theorem Normal.injective (h : Normal ℓ R M B) :
    Function.Injective (restricted ℓ R M h.normalized) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hp : project ℓ R (M v) = 0 := congrArg Subtype.val hv
  have hk : (v : V) ∈ Submodule.span ℝ ({R} : Set V) := by
    rw [← h.kernel, LinearMap.mem_ker]
    exact h.project_zero hp
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hk
  have hd : ℓ (v : V) = 0 := v.property
  rw [← ha, map_smul, h.normalized, smul_eq_mul, mul_one] at hd
  apply Subtype.ext
  change (v : V) = 0
  rw [← ha, hd, zero_smul]

theorem Normal.bijective [FiniteDimensional ℝ V] (h : Normal ℓ R M B) :
    Function.Bijective (restricted ℓ R M h.normalized) :=
  ⟨h.injective, LinearMap.surjective_of_injective h.injective⟩

/-- The actual isomorphism on the label hyperplane. -/
def Normal.equiv [FiniteDimensional ℝ V] (h : Normal ℓ R M B) :
    LinearMap.ker ℓ ≃ₗ[ℝ] LinearMap.ker ℓ :=
  LinearEquiv.ofBijective (restricted ℓ R M h.normalized) h.bijective

section Bound

variable {X W : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A uniform lower bound on a compact family of injective endomorphisms.
The compact minimum argument also works if the unit sphere is empty. -/
theorem family_lower (A : X → W →ₗ[ℝ] W)
    (hA : Continuous (fun z : X × W => A z.1 z.2))
    (hi : ∀ x, Function.Injective (A x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x v, c * ‖v‖ ≤ ‖A x v‖ := by
  have hK := (isCompact_univ (X := X)).prod (isCompact_sphere (0 : W) 1)
  have hpos : ∀ z ∈ (Set.univ : Set X) ×ˢ Metric.sphere (0 : W) 1, 0 < ‖A z.1 z.2‖ := by
    intro z hz
    have hu : ‖z.2‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hz.2
    apply norm_pos_iff.mpr
    intro hw
    have hz0 : z.2 = 0 := hi z.1 (hw.trans (map_zero _).symm)
    rw [hz0, norm_zero] at hu
    exact zero_ne_one hu
  obtain ⟨c, hc, hmin⟩ := hK.exists_forall_le' hA.norm.continuousOn hpos
  refine ⟨c, hc, ?_⟩
  intro x v
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : W) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have h := hmin (x, ‖v‖⁻¹ • v) ⟨Set.mem_univ x, hu⟩
  change c ≤ ‖A x (‖v‖⁻¹ • v)‖ at h
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hp).mp h

end Bound

/-- The pointwise estimate follows by using a one-point parameter space. -/
theorem Normal.lower [FiniteDimensional ℝ V] (h : Normal ℓ R M B) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : LinearMap.ker ℓ,
      c * ‖v‖ ≤ ‖restricted ℓ R M h.normalized v‖ := by
  let A := restricted ℓ R M h.normalized
  obtain ⟨c, hc, hl⟩ := family_lower (fun _ : Unit => A)
    (A.continuous_of_finiteDimensional.comp continuous_snd) (fun _ => h.injective)
  exact ⟨c, hc, hl ()⟩

/-- The perturbation coefficient t is J σ in Section 8. -/
def shifted (A : V →ₗ[ℝ] V) (t : ℝ) : V →ₗ[ℝ] V := A + t • LinearMap.id

theorem shifted_lower {A : V →ₗ[ℝ] V} {c t : ℝ}
    (hA : ∀ v, c * ‖v‖ ≤ ‖A v‖) (ht : |t| ≤ c/2) (v : V) :
    c/2 * ‖v‖ ≤ ‖shifted A t v‖ := by
  have h := norm_sub_le_norm_add (A v) (t • v)
  rw [norm_smul, Real.norm_eq_abs] at h
  change c/2 * ‖v‖ ≤ ‖A v + t • v‖
  linarith only [h, hA v, mul_le_mul_of_nonneg_right ht (norm_nonneg v)]

theorem shifted_bijective [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} {c t : ℝ}
    (hc : 0 < c) (hA : ∀ v, c * ‖v‖ ≤ ‖A v‖) (ht : |t| ≤ c/2) :
    Function.Bijective (shifted A t) := by
  have hinj : Function.Injective (shifted A t) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    have h := shifted_lower hA ht v
    rw [hv, norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos (half_pos hc) (norm_pos_iff.mpr hn))
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- In particular, each prescribed right side has exactly one solution,
with the same bound at all states with the given c. -/
theorem shifted_solve [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} {c t : ℝ}
    (hc : 0 < c) (hA : ∀ v, c * ‖v‖ ≤ ‖A v‖) (ht : |t| ≤ c/2) (b : V) :
    ∃! v : V, shifted A t v = b ∧ ‖v‖ ≤ (2/c) * ‖b‖ := by
  obtain ⟨hi, hs⟩ := shifted_bijective hc hA ht
  obtain ⟨v, hv⟩ := hs b
  have hl := shifted_lower hA ht v
  rw [hv] at hl
  refine ⟨v, ⟨hv, ?_⟩, fun w hw => hi (hw.1.trans hv.symm)⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hl]

section Family

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [FiniteDimensional ℝ V]

/-- The label is held fixed, so the unit sphere in the proof is independent of x.
Only R and M have to be continuous in the parameters. -/
theorem uniform_lower (ℓ : V →ₗ[ℝ] ℝ) (R : X → V) (M : X → V →ₗ[ℝ] V)
    (B : X → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : ∀ x, Normal ℓ (R x) (M x) (B x))
    (hR : Continuous R) (hM : Continuous (fun z : X × V => M z.1 z.2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x (v : LinearMap.ker ℓ),
      c * ‖v‖ ≤ ‖restricted ℓ (R x) (M x) (h x).normalized v‖ := by
  apply family_lower (fun x => restricted ℓ (R x) (M x) (h x).normalized)
  · have hv : Continuous (fun p : X × (LinearMap.ker ℓ) => (p.2 : V)) :=
      continuous_subtype_val.comp continuous_snd
    have hm : Continuous (fun p : X × (LinearMap.ker ℓ) => M p.1 (p.2 : V)) :=
      hM.comp (continuous_fst.prodMk hv)
    have hp := hm.sub ((ℓ.continuous_of_finiteDimensional.comp hm).smul (hR.comp continuous_fst))
    exact hp.subtype_mk (fun p => project_mem (h p.1).normalized (M p.1 p.2))
  · exact fun x => (h x).injective

theorem uniform_upper (ℓ : V →ₗ[ℝ] ℝ) (R : X → V) (hR : Continuous R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x v, ‖project ℓ (R x) v‖ ≤ C * ‖v‖ := by
  obtain ⟨r, hr⟩ := (isCompact_univ (X := X)).bddAbove_image hR.norm.continuousOn
  let K := max r 0
  have hk : 0 ≤ K := le_max_right _ _
  let f : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  refine ⟨1 + ‖f‖ * K, add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (norm_nonneg _) hk), ?_⟩
  intro x v
  have hbound : ‖R x‖ ≤ K := (hr ⟨x, Set.mem_univ x, rfl⟩).trans (le_max_left _ _)
  have hl : ‖ℓ v‖ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
  rw [project_apply]
  calc
    _ ≤ ‖v‖ + ‖ℓ v • R x‖ := norm_sub_le _ _
    _ = ‖v‖ + ‖ℓ v‖ * ‖R x‖ := by rw [norm_smul]
    _ ≤ ‖v‖ + ‖f‖ * ‖v‖ * K := add_le_add le_rfl
      (mul_le_mul hl hbound (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by ring

/-- The estimates in Section 5 and the normal derivative solve in Section 8
share the same constant c throughout the parameter space. -/
theorem graph_inverse (ℓ : V →ₗ[ℝ] ℝ) (R : X → V) (M : X → V →ₗ[ℝ] V)
    (B : X → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : ∀ x, Normal ℓ (R x) (M x) (B x))
    (hR : Continuous R) (hM : Continuous (fun z : X × V => M z.1 z.2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x,
      let A := restricted ℓ (R x) (M x) (h x).normalized
      (∀ v : LinearMap.ker ℓ, c * ‖v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ C * ‖M x v‖) ∧
      ∀ J σ : ℝ, |J * σ| ≤ c/2 →
        Function.Bijective (shifted A (J * σ)) ∧
        (∀ v, c/2 * ‖v‖ ≤ ‖shifted A (J * σ) v‖) ∧
        ∀ b, ∃! v, shifted A (J * σ) v = b ∧ ‖v‖ ≤ (2/c) * ‖b‖ := by
  obtain ⟨c, hc, hl⟩ := uniform_lower ℓ R M B h hR hM
  obtain ⟨C, hC, hu⟩ := uniform_upper ℓ R hR
  refine ⟨c, C, hc, hC, fun x => ⟨fun v => ⟨hl x v, hu x (M x v)⟩, ?_⟩⟩
  intro J σ hj
  exact ⟨shifted_bijective hc (hl x) hj, shifted_lower (hl x) hj, shifted_solve hc (hl x) hj⟩

end Family

end

end Cusp.Inverse
