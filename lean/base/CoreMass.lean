import Probe
import CoreRecovery
import LowMass

/-!
# Two bounds on the lower order field

The minimum spacing controls the full integral of the unweighted
field squares. On a measurable subset we instead recover the same
field from Z, Y and the base squares. Only the base squares are
extended to the whole strip, so the coefficient of the recovered
mass is independent of the subset.
-/

namespace Cusp.StripNorm.Window
open MeasureTheory Frame Chain Set

variable {κ ι E D Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {d N : ℕ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : ℝ → Ω → D} {q r : D → Q ι E} {φ ψ η : D → ℝ} {χ : Ω → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ τ M H : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem input_cont (ht : τ ∈ Icc t₀ t₁) :
    Continuous (coreInput d N (μ τ) e t q r (X τ)) := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hm : Continuous (fun _ : Ω => μ τ) := continuous_const
  unfold coreInput Orders.weighted
  refine continuous_finset_sum _ fun α _ => ?_
  exact (hm.rpow_const (fun _ => Or.inl (w.slab.pos τ ht).ne')).mul
    (((Composition.smooth e α w.slab.field).continuous.comp hx).norm.pow 2)

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

/-- The top words can be restored after integration since their
individual densities are nonnegative. -/
theorem input_control (ht : τ ∈ Icc t₀ t₁) {L : ℝ} (hL : 0 ≤ L)
    {G : Ω → ℝ} (hi : Integrable G m)
    (hd : ∀ z, G z ≤ L * Orders.weighted (lowWords κ N) (lowPower d t) (μ τ)
      (fun α => density N α.length (J τ z) (mixed e α (q-r) (X τ z))
        (mixed e α (φ-ψ) (X τ z)))) :
    (∫ z, G z ∂m) ≤ L * (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2 := by
  let v := fun (α : List κ) z => density N α.length (J τ z)
    (mixed e α (q-r) (X τ z)) (mixed e α (φ-ψ) (X τ z))
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hj : Continuous (J τ) := w.slab.spacing.comp (continuous_const.prodMk continuous_id)
  have hp := w.slab.jpos τ ht
  have iv (α : List κ) : Integrable (v α) m :=
    Spatial.integrable_slice m (density_cont
      ((Composition.smooth e α w.slab.field).continuous.comp hx)
      ((Composition.smooth e α w.slab.position).continuous.comp hx)
      hj (fun z => (hp z).ne') α.length N)
  have hv (α : List κ) : 0 ≤ ∫ z, v α z ∂m :=
    integral_nonneg fun z => (base_nonneg _ _).trans (base_le _ _ (hp z).le)
  have ic := Orders.int_combine m (lowWords κ N) (lowPower d t) (μ τ)
    (f := v) (fun α _ => iv α)
  refine (integral_mono hi (ic.const_mul L) hd).trans ?_
  rw [integral_const_mul, Orders.integral_combine m _ _ _ (fun α _ => iv α),
    stripSize_sq m μ J d N e t X _ _ τ hp]
  refine mul_le_mul_of_nonneg_left ?_ hL
  simpa only [one_mul] using
    (low_sum_le (d := d) (t := t) (N := N) (w.slab.pos τ ht) zero_le_one
      (u := fun α => ∫ z, v α z ∂m) hv (fun α _ => (one_mul _).symm.le))

theorem input_mass (ht : τ ∈ Icc t₀ t₁) :
    μ τ * (∫ z, coreInput d N (μ τ) e t q r (X τ) z ∂m) ≤
      (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2 := by
  have hi := (Spatial.integrable_slice m (w.input_cont ht)).const_mul (μ τ)
  rw [← integral_const_mul, ← one_mul ((stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2)]
  refine w.input_control ht zero_le_one hi fun z => ?_
  rw [one_mul, coreInput, Orders.weighted, Orders.weighted, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (w.slab.pos τ ht).le _)
  exact (mul_le_mul_of_nonneg_right (w.slab.lower τ ht z) (sq_nonneg _)).trans
    (full_sq _ _ (w.slab.jpos τ ht z).le (w.slab.upper τ ht z))

theorem input_recovery :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ τ ∈ Icc t₀ t₁,
      (∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) →
      ∀ center : Set Ω, MeasurableSet center →
        (∫ z, center.indicator (coreInput d N (μ τ) e t q r (X τ)) z ∂m) ≤
          B₁ * ((∫ z, coreZY center d N (μ τ) e t b q r S (X τ) z ∂m) +
            (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2) := by
  obtain ⟨L,hL,hr⟩ := w.test.core_recovery (κ := κ) (D := D)
  refine ⟨L,hL,?_⟩
  intro τ ht h center hc
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have iu := (Spatial.integrable_slice m (w.input_cont ht)).indicator hc
  have iz : Integrable (coreZY center d N (μ τ) e t b q r S (X τ)) m := by
    have iv (α : List κ) : Integrable (fun z => zyField e b q r S α (X τ z)) m :=
      Spatial.integrable_slice m (centralSquare_continuous e α hx w.graph w.ref
        (fun z => (h z).regular) (fun z => (w.metric _ (w.here τ ht z)).continuousAt))
    exact (Orders.int_combine m (lowWords κ N) (lowPower d t) (μ τ)
      (f := fun α z => zyField e b q r S α (X τ z)) (fun α _ => iv α)).indicator hc
  rw [mul_add, add_comm, ← sub_le_iff_le_add, ← integral_const_mul,
    ← integral_sub iu (iz.const_mul L)]
  refine w.input_control ht hL (iu.sub (iz.const_mul L)) fun z => ?_
  have hp := (w.slab.jpos τ ht z).le
  have hw (α : List κ) := Real.rpow_nonneg (w.slab.pos τ ht).le (2 * lowPower d t α)
  by_cases hz : z ∈ center
  · rw [indicator_of_mem hz, coreZY, indicator_of_mem hz, sub_le_iff_le_add, add_comm,
      ← mul_add, coreInput]
    unfold Orders.weighted
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [← mul_add, mul_left_comm L]
    refine mul_le_mul_of_nonneg_left ?_ (hw α)
    have hu : (q (X τ z)).2.1.1 ≤ 1 := (w.spacing τ ht z).trans_le (w.slab.upper τ ht z)
    exact (hr (h z) (w.here τ ht z) hu α (mixed e α (φ-ψ) (X τ z))).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (base_le _ _ hp)) hL)
  · rw [indicator_of_not_mem hz, coreZY, indicator_of_not_mem hz, mul_zero, sub_zero]
    exact mul_nonneg hL (Finset.sum_nonneg fun α _ => mul_nonneg (hw α)
      ((base_nonneg _ _).trans (base_le _ _ hp)))

end Cusp.StripNorm.Window
