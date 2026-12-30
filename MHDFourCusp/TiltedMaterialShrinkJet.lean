import MHDFourCusp.TiltedMaterialShrink
import Embedding
import Germ

/-!
# From the uncut packed density to Sobolev on a child cut

The state space, linear units and list of paid words are parameters.
The packed density below is the one built from StripNorm.density, not
a family of assumed pointwise bounds. An extension is required only
for a smooth germ: no mass is evaluated away from the child.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace MHDFourCusp.MaterialShrink
open Cusp Cusp.Cell Cusp.Chain Set Filter Topology MeasureTheory
open scoped ContDiff

variable {D F κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq κ]

def power (t : κ) (α : List κ) : ℝ :=
  Weights.b (Weights.s₀ 3) α.length (α.count t)

def afterSobolev (t : κ) (α : List κ) : ℝ :=
  Weights.b (Weights.s₀ 3) (α.length+2) (α.count t)

def low (t : κ) (α : List κ) : ℝ :=
  max 0 (Weights.degree α.length (α.count t) - 12)

theorem low_reserve (t : κ) (α : List κ) (hα : 14 ≤ α.length) :
    afterSobolev t α + 1/2 + 1/10 ≤ low t α := by
  have hlen : (14:ℝ) ≤ α.length := by exact_mod_cast hα
  have hc : (0:ℝ) ≤ α.count t := Nat.cast_nonneg _
  unfold afterSobolev low
  refine le_trans ?_ (le_max_right _ _)
  norm_num [Weights.b,Weights.s₀,Weights.sob,Weights.degree]
  rcases max_choice (0:ℝ) (9/10*((α.length:ℝ)+2)+3/10*(α.count t:ℝ)-96/5) with h | h <;>
    rw [h] <;> linarith

theorem afterSobolev_zero (t : κ) (α : List κ) (hα : α.length ≤ 14) :
    afterSobolev t α = 0 := by
  have hc : (α.count t:ℝ) ≤ α.length := by exact_mod_cast List.count_le_length
  have hlen : (α.length:ℝ) ≤ 14 := by exact_mod_cast hα
  exact Weights.b_zero (by linarith) (by norm_num [Weights.s₀,Weights.sob]; linarith)

omit [DecidableEq κ] in
theorem linear_mixed (e : κ → D) (S : F →L[ℝ] F) (α : List κ)
    {f : D → F} (hf : ContDiff ℝ ∞ f) (x : D) :
    mixed e α (S ∘ f) x = S (mixed e α f x) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    have h : directional e i (S ∘ f) = S ∘ directional e i f := by
      funext y
      exact DFunLike.congr_fun
        (S.hasFDerivAt.comp y ((contDiff_infty_iff_fderiv.mp hf).1 y).hasFDerivAt).fderiv (e i)
    rw [mixed_cons,h,mixed_cons]
    exact ih (Composition.smooth e [i] hf)

/-- A common integrable majorant, with no norm estimates supplied on any
lower-dimensional set. The zero jet is not among the paid words. -/
def Mass (a b : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D) (e : κ → D)
    (t : κ) (v : D) (f : D → F) (S : F →L[ℝ] F) (m E : ℝ) (N : ℕ) : Prop :=
  ∃ d : Icc a b → ℝ, Integrable d (cellVolume a b) ∧
    (∫ z, d z ∂cellVolume a b) ≤ E ∧
    ∀ α : List κ, 0 < α.length → α.length ≤ N → ∀ z : Icc a b,
      m^(2*power t α) * (m * ‖S (mixed e α f (v + L z.val))‖^2) ≤ d z

/-- Instantiate the majorant by the actual sum, including its top inverse
spacing term. No estimate of the number of words is needed. -/
theorem mass_of_strip {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    (a b : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D) (e : κ → D)
    (t : κ) (v : D) (f : D → Frame.Q ι X) (S : Frame.Q ι X →L[ℝ] Frame.Q ι X)
    (m E : ℝ) (N : ℕ) (words : Finset (List κ)) (J : Icc a b → ℝ) (P : List κ → Icc a b → ℝ)
    (hm : 0 ≤ m) (hJ : ∀ z, m ≤ J z) (hJ₁ : ∀ z, J z ≤ 1)
    (hw : ∀ α : List κ, 0 < α.length → α.length ≤ N → α ∈ words)
    (hsum :
      let d := fun z : Icc a b => ∑ α ∈ words, m^(2*power t α) *
        StripNorm.density N α.length (J z) (S (mixed e α f (v + L z.val))) (P α z)
      Integrable d (cellVolume a b) ∧ (∫ z, d z ∂cellVolume a b) ≤ E) :
    Mass a b L e t v f S m E N := by
  refine ⟨_, hsum.1, hsum.2, ?_⟩
  intro α ha hn z
  have hj := hm.trans (hJ z)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun β : List κ => m^(2*power t β) *
      StripNorm.density N β.length (J z) (S (mixed e β f (v + L z.val))) (P β z))
    (fun β _ => mul_nonneg (Real.rpow_nonneg hm _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hj))) (hw α ha hn))
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (hJ z) (sq_nonneg _)).trans
      (StripNorm.full_sq _ _ hj (hJ₁ z))) (Real.rpow_nonneg hm _)

variable [Fintype κ] [CompleteSpace F]

theorem jet_sobolev (A B : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin 3 → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : Strip.Point 2), Icc a b ⊆ Icc A B →
      (∀ i, a i < b i) → ∀ (v : D) (f : D → F) (S : F →L[ℝ] F) (m E : ℝ) (N : ℕ),
      0 < m → m ≤ 1 →
      (∃ g : D → F, ContDiff ℝ ∞ g ∧ ∀ y : Icc a b, g =ᶠ[𝓝 (v + L y.val)] f) →
      Mass a b L e t v f S m E N →
      ∀ (β : List κ), 0 < β.length → β.length+2 ≤ N → ∀ z : Icc a b,
      Real.sqrt m * (m ^ afterSobolev t β * ‖S (mixed e β f (v + L z.val))‖) ≤
        C * Real.sqrt E / Real.sqrt ((cellVolume a b).real univ) := by
  obtain ⟨C,hC,hsob⟩ := weighted_sobolev (F := F) A B L e t p hspace hL
  refine ⟨C,hC,?_⟩
  rintro a b hsub hab v f S m E N hm hm₁ ⟨g,hg,heq⟩ ⟨d,hI,hE,hbound⟩ β hβ hN z
  let r := afterSobolev t β
  let T := (m^r) • S
  let u := mixed e β (T ∘ g)
  have hu : ContDiff ℝ ∞ u := Composition.smooth e β (T.contDiff.comp hg)
  have jet (α : List κ) (y : Icc a b) :
      mixed e α u (v + L y.val) = T (mixed e (β++α) f (v + L y.val)) := by
    unfold u
    rw [← Embedding.mixed_append, linear_mixed e T _ hg,
      (Germ.mixed_eventuallyEq e (β++α) (heq y)).self_of_nhds]
  have hj := jet [] z
  rw [List.append_nil] at hj
  have hz : ‖u (v + L z.val)‖ = m ^ r * ‖S (mixed e β f (v + L z.val))‖ := by
    change u (v + L z.val) = _ at hj
    rw [hj,show ∀ w, T w = (m^r) • S w from fun _ => rfl,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hm.le _)]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (cell_mass_pos hab))).mpr
  rw [mul_comm _ (Real.sqrt ((cellVolume a b).real univ)), ← hz]
  apply hsob a b hsub hab v u m E (fun _ => m) hu hm.le (fun _ => le_rfl) _ z
  intro α hα ht
  have hc : Continuous (fun y : Icc a b => mixed e α u (v + L y.val)) :=
    (Composition.smooth e α hu).continuous.comp
      (continuous_const.add (L.continuous.comp continuous_subtype_val))
  have hi : Integrable (fun y : Icc a b => m * ‖mixed e α u (v + L y.val)‖^2) (cellVolume a b) :=
    ((hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul m
  refine ⟨hi, (integral_mono hi hI ?_).trans hE⟩
  intro y
  have hp : power t (β++α) ≤ r := by
    unfold power r afterSobolev
    rw [List.count_append, List.count_eq_zero_of_not_mem ht, add_zero, List.length_append, Nat.cast_add]
    exact Weights.b_mono _ (add_le_add le_rfl (by exact_mod_cast hα)) le_rfl
  have hs : (m^r)^2 = m ^ (2*r) := by
    rw [two_mul,Real.rpow_add hm,pow_two]
  change m * ‖mixed e α u (v + L y.val)‖^2 ≤ d y
  rw [jet,show ∀ w, T w = (m^r) • S w from fun _ => rfl,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hm.le _),mul_pow,hs,mul_left_comm]
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hm hm₁ (mul_le_mul_of_nonneg_left hp zero_le_two))
    (mul_nonneg hm.le (sq_nonneg _))).trans
      (hbound _ (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) y)

end MHDFourCusp.MaterialShrink
end

#print axioms MHDFourCusp.MaterialShrink.mass_of_strip
#print axioms MHDFourCusp.MaterialShrink.jet_sobolev
