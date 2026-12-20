import RawEntries
import LocalRows

/-!
# Identifying the differentiated source on a physical graph

The principal coefficients are smooth at the actual value. At each
derivative step we use a neighborhood on which the two factors are
differentiable. This avoids a common smooth extension and places no
smoothness requirement on the reference coefficients. Subtraction
precedes differentiation, including for the empty derivative word.
-/
namespace Cusp.StripNorm.Frozen

open Filter Frame
open scoped ContDiff Topology

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {x : D}

section LocalRules
open Commutator

variable {f g : D → ℝ}

theorem nearby_diff (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z := by
  have h1 : ContDiffAt ℝ 1 f x := hf.of_le (by simp)
  exact (h1.eventually (by simp)).mono fun _ hz => hz.differentiableAt le_rfl

theorem step_smooth (e : κ → D) (i : κ) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (directional e i f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem mixed_add_at (e : κ → D) (α : List κ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    mixed (directional e) α (f + g) x =
      mixed (directional e) α f x + mixed (directional e) α g x := by
  induction α generalizing f g with
  | nil => rfl
  | cons i α ih =>
    have h : directional e i (f + g) =ᶠ[𝓝 x] directional e i f + directional e i g := by
      filter_upwards [nearby_diff hf, nearby_diff hg] with z hz hw
      unfold directional
      rw [fderiv_add' hz hw]
      rfl
    exact (Difference.mixed_congr e α h).eq_of_nhds.trans
      (ih (step_smooth e i hf) (step_smooth e i hg))

theorem leibniz_at (e : κ → D) (α : List κ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    mixed (directional e) α (f * g) x = terms (directional e) 0 α f g x := by
  induction α generalizing f g with
  | nil => simp [mixed, terms, splits]
  | cons i α ih =>
    have h : directional e i (f * g) =ᶠ[𝓝 x]
        directional e i f * g + f * directional e i g := by
      filter_upwards [nearby_diff hf, nearby_diff hg] with z hz hw
      change fderiv ℝ (fun u => f u * g u) z (e i) =
        fderiv ℝ f z (e i) * g z + f z * fderiv ℝ g z (e i)
      rw [fderiv_mul hz hw]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    have hu := step_smooth e i hf
    have hv := step_smooth e i hg
    rw [mixed, (Difference.mixed_congr e α h).eq_of_nhds,
      mixed_add_at e α (f := directional e i f * g) (g := f * directional e i g)
        (hu.mul hg) (hf.mul hv), ih hu hg, ih hf hv, terms_cons]
    rfl

variable {τ : Type*}

theorem mixed_sum_at (e : κ → D) (α : List κ) (s : Finset τ)
    {u : τ → D → ℝ} (hu : ∀ i, ContDiffAt ℝ ∞ (u i) x) :
    ContDiffAt ℝ ∞ (∑ i ∈ s, u i) x ∧
    mixed (directional e) α (∑ i ∈ s, u i) x = ∑ i ∈ s, mixed (directional e) α (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have hz : ContDiff ℝ ∞ (0 : D → ℝ) := contDiff_const
    refine ⟨hz.contDiffAt, ?_⟩
    simpa only [sub_self, Pi.zero_apply] using congrFun (Difference.mixed_sub e α hz hz) x
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨(hu i).add ih.1, (mixed_add_at e α (hu i) ih.1).trans (congrArg (_ + ·) ih.2)⟩

variable [Fintype τ] {A A₀ u v : τ → D → ℝ}

/-- Local analogue of Difference.differentiate_row. The differentiated
components are smooth globally, so their derivatives commute directly. -/
theorem row_at (e : κ → D) (ν : τ → κ) (α : List κ)
    (ha : ∀ i, ContDiffAt ℝ ∞ (A i) x) (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    mixed (directional e) α (Difference.row e ν A u) x =
      Difference.row e ν A (Difference.column e α u) x +
      Difference.commutator e ν α A u x := by
  have hd (i : τ) := (smooth_rules e).stable (ν i) (hu i)
  have hs (i : τ) : ContDiffAt ℝ ∞ (A i * directional e (ν i) (u i)) x :=
    (ha i).mul (hd i).contDiffAt
  unfold Difference.row Difference.commutator Difference.column
  rw [(mixed_sum_at e α Finset.univ (u := fun i => A i * directional e (ν i) (u i)) hs).2,
    Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leibniz_at e α (ha i) (hd i).contDiffAt, separate_principal,
    commute_mixed (smooth_rules e) α (ν i) (hu i)]
  rfl

theorem commuted_at (e : κ → D) (ν : τ → κ) (α : List κ)
    (ha : ∀ i, ContDiffAt ℝ ∞ (A i) x) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (h : Difference.row e ν A u =ᶠ[𝓝 x] f)
    (h₀ : Difference.row e ν A₀ v =ᶠ[𝓝 x] g) :
    Difference.error e ν α A A₀ u v f g x =
      Difference.row e ν A (Difference.column e α (u - v)) x := by
  have he := (Difference.mixed_congr e α (Difference.subtract e ν hu hv h h₀)).eq_of_nhds
  have hd (i : τ) : ContDiff ℝ ∞ ((u - v) i) := (hu i).sub (hv i)
  rw [row_at e ν α ha hd] at he
  exact (eq_sub_of_add_eq he).symm

end LocalRules

open Chain Composition

theorem column_project {τ V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : κ → D) (α : List κ) (Z : τ → V →L[ℝ] ℝ) {q r : D → V}
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    Difference.column e α (components Z q - components Z r) = components Z (mixed e α (q-r)) := by
  funext i z
  have he : (components Z q - components Z r) i = Z i ∘ (q - r) := by
    funext w
    exact (map_sub (Z i) (q w) (r w)).symm
  have hd : ContDiff ℝ ∞ (q-r) := hq.sub hr
  rw [Difference.column, he]
  exact mixed_projection e α hd (Z i) z

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E} {q r : D → Q ι E}

/-- The undifferentiated value q sets the coefficients, while w supplies
the argument of the principal operator. -/
theorem principal_row (e : κ → D) (b : Normal.Symbols ι E) (t a : κ) (y : ι → κ)
    (L : Output ι E →L[ℝ] ℝ) (q : D → Q ι E) {w : D → Q ι E}
    (hw : ContDiff ℝ ∞ w) (x : D) :
    Difference.row e Prod.fst (entries (entry b t a y L) q) (components component w) x =
      L (principal b t a y (q x, fun i => directional e i w x)) := by
  rw [Difference.row, Finset.sum_apply, expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (entry b t a y L i (q x) * ·) (mixed_projection e [i.1] hw (component i) x)

theorem equation_row (L : Output ι E →L[ℝ] ℝ) (hq : ContDiff ℝ ∞ q)
    (h : ∀ᶠ z in 𝓝 x, residual b t a y (site e q z) = 0) :
    Difference.row e Prod.fst (entries (entry b t a y L) q) (components component q) =ᶠ[𝓝 x]
      (L ∘ forcing b) ∘ q := by
  filter_upwards [h] with z hz
  rw [principal_row e b t a y L q hq z]
  exact congrArg L (sub_eq_zero.mp hz).symm

/-- The scalar source of the composition estimate is exactly the chosen
component of the principal row of the commuted graph difference. -/
theorem source_eq_principal (L : Output ι E →L[ℝ] ℝ)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (h : ∀ᶠ z in 𝓝 x, residual b t a y (site e q z) = 0)
    (h₀ : ∀ᶠ z in 𝓝 x, residual b t a y (site e r z) = 0)
    (hs : ∀ i, ContDiffAt ℝ ∞ (entry b t a y L i) (q x)) (α : List κ) :
    Composition.source e Prod.fst α (entry b t a y L) component (L ∘ forcing b) q r x =
      L (principal b t a y (q x, fun i => directional e i (mixed e α (q-r)) x)) := by
  have hd : ContDiff ℝ ∞ (q-r) := hq.sub hr
  have ha (i : Index κ ι E) : ContDiffAt ℝ ∞ (entries (entry b t a y L) q i) x :=
    (hs i).comp x hq.contDiffAt
  have hu (i : Index κ ι E) : ContDiff ℝ ∞ (components component q i) :=
    (component i).contDiff.comp hq
  have hv (i : Index κ ι E) : ContDiff ℝ ∞ (components component r i) :=
    (component i).contDiff.comp hr
  rw [Composition.source, commuted_at e Prod.fst α ha hu hv
    (equation_row L hq h) (equation_row L hr h₀), column_project e α component hq hr]
  exact principal_row e b t a y L q (Composition.smooth e α hd) x

end Cusp.StripNorm.Frozen
