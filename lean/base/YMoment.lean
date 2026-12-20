import TimeExchange
import YMomentAux

/-!
# The gain for an actual transverse column on a slice

First form the derivatives of W and K on the graph. They are continuous
even for a word with no time derivative. For a word containing t, the
local value equations identify this same continuous pair with a shifted
derivative of the two right hand sides. Thus no global regularity of the
right hand sides outside the graph is needed.
-/

namespace Cusp.StripNorm
open MeasureTheory Chain Frame Weights
open scoped ContDiff Topology
noncomputable section

variable {ι κ D E Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {Y : Ω → D} {J : Ω → ℝ}

def YMoment.pair (e : κ → D) (q r : D → Q ι E) (Y : Ω → D)
    (α : List κ) (i : ι) (z : Ω) : E × ℝ :=
  let w := column (mixed e α (q-r) (Y z))
  (w.w i,w.k i)

variable [TopologicalSpace Ω]

theorem YMoment.continuous (hY : Continuous Y)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (Y z)) (α : List κ) :
    Continuous (fun z => (b.coeff (q (Y z))).V) ∧
    ∀ i, Continuous (YMoment.pair e q r Y α i) := by
  have cq : Continuous (q ∘ Y) := continuous_iff_continuousAt.mpr fun z =>
    ((h z).graph.continuous.comp hY).continuousAt
  have cw : Continuous (mixed e α (q-r) ∘ Y) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((Composition.smooth e α ((h z).graph.sub (h z).ref)).continuous.comp hY).continuousAt
  exact ⟨cq.snd.snd.fst, fun i => ((continuous_apply i).comp cw.snd.snd.snd).prodMk
    ((continuous_apply i).comp cw.snd.fst.snd)⟩

variable [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  (m : Measure Ω) [IsFiniteMeasure m]

/-- This also covers the case of zero time count. -/
theorem y_integrable (hY : Continuous Y) (cJ : Continuous J)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (Y z)) (α : List κ) :
    Integrable (fun z => J z * Equivalence.sq
      ((b.coeff (q (Y z))).Y (column (mixed e α (q-r) (Y z))))) m := by
  obtain ⟨cv,cp⟩ := YMoment.continuous hY h α
  have hi := YMoment.integrable m cJ cv cp
  simpa only [Column.Coeff.Y, YMoment.pair] using hi

variable [DecidableEq κ] {d N : ℕ} {α : List κ} {μ M F L : ℝ}

set_option maxHeartbeats 600000 in
theorem y_moment (hY : Continuous Y) (cJ : Continuous J) (hj : ∀ z, 0 < J z)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (Y z))
    (hr : ∀ z, ValueRate.Equations e t b r ψ (Y z)) (hp : ContDiff ℝ ∞ ψ)
    (hψ : ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (Y z)] fun w => (r w).2.1.2 i)
    (hμ : 0 < μ) (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ)) (hy : ∀ i, y i ≠ t)
    (hM : 1 ≤ M) (hv : ∀ z, ‖(b.coeff (q (Y z))).V‖ ^ 2 ≤ M) (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hval : ∀ β : List κ, β.length = N →
      Exchange.weight μ (s₀ d) t β * Exchange.size m J
        (fun z => mixed e β ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) (Y z)) ≤ L * F)
    (hn : α.length = N) (ht : t ∈ α) :
    Integrable (fun z => J z * Equivalence.sq
      ((b.coeff (q (Y z))).Y (column (mixed e α (q-r) (Y z))))) m ∧
    Exchange.weight μ (s₀ d) t α ^ 2 * (∫ z, J z * Equivalence.sq
      ((b.coeff (q (Y z))).Y (column (mixed e α (q-r) (Y z)))) ∂m) ≤
        yCost ι M L * μ ^ (3/5 : ℝ) * F ^ 2 := by
  obtain ⟨cv,cp⟩ := YMoment.continuous hY h α
  have hn' : 2 * s₀ d ≤ (α.length : ℝ) := by rw [hn]; exact hN
  have hg (i : ι) : Exchange.weight μ (s₀ d) t α * Exchange.size m J (YMoment.pair e q r Y α i) ≤
      μ ^ (3/10 : ℝ) * (L * F) := by
    have he : YMoment.pair e q r Y α i = fun z => mixed e (Exchange.shift t (y i) α)
        ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) (Y z) :=
      funext fun z => (h z).time_exchange (hr z) hp (hψ z) ht i
    rw [he, Exchange.weight_shift ht (hy i) hμ (top_threshold hd hn'), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hval _ ((Exchange.shift_counts ht (hy i)).1.trans hn))
      (Real.rpow_pos_of_pos hμ _).le
  have hu := YMoment.integrate m cJ hj cv cp hM hv hμ
    (Exchange.weight_pos hμ (s₀ d) t α).le hL hF hg
  refine ⟨y_integrable m hY cJ h α, ?_⟩
  simpa only [Column.Coeff.Y, YMoment.pair] using hu

end
end Cusp.StripNorm
