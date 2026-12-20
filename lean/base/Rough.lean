import Application
import Words
import Attachment
import RowBound

/-!
# The rough estimate for a quasilinear row, including order zero

A row is a finite sum of coefficients A_j(q) times derivatives of
linear components Z_j(q). The direction assigned to a summand may repeat.
The estimates on q-r are those used in the composition theorem. No mixed
derivative of a coefficient and no commutator is assumed to satisfy a bound.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff Topology
noncomputable section

variable {ι τ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype τ]

def entries (A : τ → F → ℝ) (q : E → F) : τ → E → ℝ := fun j => A j ∘ q
def components (Z : τ → F →L[ℝ] ℝ) (q : E → F) : τ → E → ℝ := fun j => Z j ∘ q

def source (e : ι → E) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (f : F → ℝ) (q r : E → F) :=
  Difference.error e ν α (entries A q) (entries A r) (components Z q) (components Z r)
    (f ∘ q) (f ∘ r)

variable {e : ι → E} {ν : τ → ι} {A : τ → F → ℝ} {Z : τ → F →L[ℝ] ℝ} {f : F → ℝ}

theorem row_smooth {B v : τ → E → ℝ} (e : ι → E) (ν : τ → ι)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hv : ∀ j, ContDiff ℝ ∞ (v j)) :
    ContDiff ℝ ∞ (Difference.row e ν B v) :=
  Difference.smooth_sum Finset.univ (fun j =>
    (hB j).mul ((Commutator.smooth_rules e).stable (ν j) (hv j)))

theorem source_smooth (e : ι → E) (ν : τ → ι) (α : List ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) {q r : E → F} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (source e ν α A Z f q r) := by
  have hB (j : τ) : ContDiff ℝ ∞ (entries A q j) := (hA j).comp hq
  have hd (j : τ) : ContDiff ℝ ∞ ((entries A q - entries A r) j) :=
    (hB j).sub ((hA j).comp hr)
  have hz (j : τ) : ContDiff ℝ ∞ (components Z r j) := (Z j).contDiff.comp hr
  have hv (j : τ) : ContDiff ℝ ∞ ((components Z q - components Z r) j) :=
    ((Z j).contDiff.comp hq).sub (hz j)
  have hcol (j : τ) : ContDiff ℝ ∞
      (Difference.column e α (components Z q - components Z r) j) := smooth e α (hv j)
  have hc := Difference.differentiate_row e ν α hB hv
  unfold source Difference.error Difference.forcing
  rw [add_comm] at hc
  rw [eq_sub_of_add_eq hc.symm]
  exact (smooth e α (((hf.comp hq).sub (hf.comp hr)).sub (row_smooth e ν hd hz))).sub
    ((smooth e α (row_smooth e ν hB hv)).sub (row_smooth e ν hB hcol))

variable {T Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι] {m : Measure Ω} [IsFiniteMeasure m]
  {P : Family T Ω} {d N : ℕ} {t : ι} {X : T → Ω → E} {q r : T → E → F}
  {K : Set F} {C B : ℝ} {α : List ι}

/-- The single extra derivative of the reference occurs only when all
directions fall on its differentiated component. -/
theorem Data.rough_control (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (hn : α.length ≤ N) :
    Control m (Selection.flat P) (Selection.adjusted P d α.length (α.count t) (-4/5))
      (fun s x => source e ν α A Z f (q s) (r s) (X s x)) := by
  refine RowBound.rough m P d α.length (α.count t) e t X ν α
    (A := fun s => entries A (q s)) (A₀ := fun s => entries A (r s))
    (z := fun s => components Z (q s)) (z₀ := fun s => components Z (r s))
    (f := fun s => f ∘ q s) (f₀ := fun s => f ∘ r s) le_rfl le_rfl
    (fun s => (hf.comp (h.state s)).sub (hf.comp (h.ref s)))
    (fun s j => ((hA j).comp (h.state s)).sub ((hA j).comp (h.ref s)))
    (fun s j => (Z j).contDiff.comp (h.ref s)) hB
    (fun j β hb => bg j β (hb.trans (Nat.add_le_add_right hn 1))) ?_ ?_ ?_
  · exact fun _ hl ht => h.coefficient_cost hf hn hl ht (by norm_num)
  · exact fun j _ hl ht => h.coefficient_cost (hA j) hn hl ht (by norm_num)
  · exact fun j _ _ ha hb ho ht => h.attached (hA j) (Z j) hn ha hb ho ht

theorem Data.rough (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (hn : α.length ≤ N) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, Slice.weight P d α.length (α.count t) s *
      Exchange.size m 1 (source e ν α A Z f (q s) (r s) ∘ X s) ≤
        L * P.μ s ^ (-4/5 : ℝ) * P.F s :=
  measured (h.rough_control ν hA Z hf hB bg hn) (fun s =>
    (source_smooth e ν α hA Z hf (h.state s) (h.ref s)).continuous.comp (h.cont s))

theorem Data.rough_all [Fintype ι] (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List ι, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m 1 (source e ν α A Z f (q s) (r s) ∘ X s) ≤
          L * (P.μ s ^ (-4/5 : ℝ) * P.F s) := by
  refine uniform_words (B := fun s => P.μ s ^ (-4/5 : ℝ) * P.F s)
    (fun s => mul_nonneg (Real.rpow_pos_of_pos (P.pos s) _).le (P.nonneg s)) _ ?_
  intro α hn
  simpa only [mul_assoc] using h.rough ν hA Z hf hB bg hn

/-- Apply the estimate to the actual left hand side of the differentiated
equation. Both input equations are imposed before differentiation. -/
theorem Data.commuted [Fintype ι] (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (eq : ∀ s x, Difference.row e ν (entries A (q s)) (components Z (q s)) =ᶠ[𝓝 (X s x)] f ∘ q s)
    (refeq : ∀ s x, Difference.row e ν (entries A (r s)) (components Z (r s)) =ᶠ[𝓝 (X s x)] f ∘ r s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List ι, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m 1 (Difference.row e ν (entries A (q s))
          (Difference.column e α (components Z (q s) - components Z (r s))) ∘ X s) ≤
          L * (P.μ s ^ (-4/5 : ℝ) * P.F s) := by
  obtain ⟨L,hL,hall⟩ := h.rough_all ν hA Z hf hB bg
  refine ⟨L,hL,?_⟩
  intro α hn s
  have he : Difference.row e ν (entries A (q s))
      (Difference.column e α (components Z (q s) - components Z (r s))) ∘ X s =
      source e ν α A Z f (q s) (r s) ∘ X s := by
    funext x
    exact Difference.commuted e ν α
      (fun j => (hA j).comp (h.state s))
      (fun j => (Z j).contDiff.comp (h.state s))
      (fun j => (Z j).contDiff.comp (h.ref s)) (eq s x) (refeq s x)
  rw [he]
  exact hall α hn s

end
end Cusp.Composition
