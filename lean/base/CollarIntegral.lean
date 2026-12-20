import CollarFlux
import EntryCollar

/-!
# The integrated spatial boundary term

The derivative of the squared cutoff vanishes off the two collars.
On their union the spacing has a fixed positive lower bound. This
allows the same flux constant for every time and every derivative
word. The collars may overlap.
-/

namespace Cusp.StripNorm
open MeasureTheory Set Chain Frame
open scoped ContDiff
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {left right : Set Ω}

theorem collar_dominated {f p : Ω → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf : Integrable f m) (hp : Integrable p m) (hp₀ : ∀ z, 0 ≤ p z)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (off : ∀ z, z ∉ left ∪ right → f z = 0)
    (bound : ∀ z ∈ left ∪ right, f z ≤ D * p z) :
    (∫ z, f z ∂m) ≤ D * ((∫ z in left, p z ∂m) + (∫ z in right, p z ∂m)) := by
  have il := hp.indicator hL
  have ir := hp.indicator hR
  rw [← integral_indicator hL, ← integral_indicator hR, ← integral_add' il ir,
    ← integral_const_mul]
  apply integral_mono hf ((il.add ir).const_mul D)
  intro z
  change f z ≤ D * (left.indicator p z + right.indicator p z)
  by_cases hl : z ∈ left
  · rw [indicator_of_mem hl]
    refine (bound z (Or.inl hl)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right ?_) hD)
    exact Set.indicator_nonneg (fun x _ => hp₀ x) z
  rw [indicator_of_not_mem hl, zero_add]
  by_cases hr : z ∈ right
  · rw [indicator_of_mem hr]
    exact bound z (Or.inr hr)
  rw [indicator_of_not_mem hr, mul_zero, off z (fun h => h.elim hl hr)]

namespace Window
variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ} {J : ℝ → Ω → ℝ}
  {μ : ℝ → ℝ} {d N : ℕ} {K : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ τ M H j : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem normal_flux_continuous (ht : τ ∈ Icc t₀ t₁) (α : List κ) :
    Continuous (fun z => chartFlux e q r b S α .a (X τ z) +
      chartGeoFlux e q r b S α .a (X τ z)) := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hk := w.here τ ht z
  have hb := w.test.regular _ hk
  have hs := w.metric _ hk
  have hj : (q (X τ z)).2.1.1 ≠ 0 := by
    rw [w.spacing τ ht z]
    exact (w.slab.jpos τ ht z).ne'
  exact ((chartFlux_smooth e α .a w.graph w.ref hb hs hj).add
    (chartGeoFlux_smooth e α .a w.graph w.ref hb hs)).continuousAt.comp hx.continuousAt

variable [Fintype κ] [DecidableEq κ]

theorem plain_cont (τ : ℝ) :
    Continuous (plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ) := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  refine continuous_finset_sum _ fun α _ => ?_
  have hu := (Composition.smooth e α w.slab.field).continuous.comp hx
  have hf := (Composition.smooth e α w.slab.position).continuous.comp hx
  exact ((((hu.fst.norm.pow 2).add (hf.pow 2)).add (hu.snd.fst.fst.pow 2)).add
    (array_cont hu.snd.fst.snd)).add
    ((hu.snd.snd.fst.norm.pow 2).add (array_cont hu.snd.snd.snd))

variable [FiniteDimensional ℝ E] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

theorem collar_bound (hk : IsCompact K) (hj : 0 < j)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z)
    (cut : Ω → ℝ) (hcut : Continuous cut) (off : ∀ z, z ∉ left ∪ right → cut z = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ ∈ Icc t₀ t₁, ∀ ε : ℝ, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ z ∂m) +
        (∫ z in right, plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ z ∂m)) ≤ ε ^ 2 →
      ∀ α : List κ, α.length = N →
        (∫ z, cut z * (chartFlux e q r b S α .a (X τ z) +
          chartGeoFlux e q r b S α .a (X τ z)) ∂m) ≤ D * ε ^ 2 := by
  obtain ⟨L,hL₀,hflux⟩ := w.test.collar_flux hk w.metric hj e
  obtain ⟨R,hR₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcut.continuousOn
  have hb : 0 ≤ max 0 R * L := mul_nonneg (le_max_left _ _) hL₀
  refine ⟨max 0 R * L, hb, ?_⟩
  intro τ ht ε he α hn
  let p := plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ
  have hp : ∀ z, 0 ≤ p z := fun _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (base_nonneg _ _) (state_nonneg _)
  have hi := Cusp.Spatial.integrable_slice m (hcut.mul (w.normal_flux_continuous ht α))
  have ip : Integrable p m := Cusp.Spatial.integrable_slice m (w.plain_cont τ)
  refine (collar_dominated hb hi ip hp hL hR
    (fun z hz => by rw [off z hz, zero_mul]) ?_).trans ?_
  · intro z hz
    have hjz : j ≤ (q (X τ z)).2.1.1 := by rw [w.spacing τ ht z]; exact hl τ ht z hz
    have hf := hflux q r φ ψ α _ (w.here τ ht z) hjz
    have hc : |cut z| ≤ max 0 R := by
      rw [← Real.norm_eq_abs]
      exact (hR₀ z (mem_univ _)).trans (le_max_right _ _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc]
    refine mul_le_mul hc (hf.trans (mul_le_mul_of_nonneg_left ?_ hL₀))
      (abs_nonneg _) (le_max_left _ _)
    exact Finset.single_le_sum (f := fun β => base (mixed e β (q-r) (X τ z))
      (mixed e β (φ-ψ) (X τ z)) + state (mixed e β (q-r) (X τ z)))
      (fun _ _ => add_nonneg (base_nonneg _ _) (state_nonneg _)) (mem_words.mpr hn.le)
  · have hs : 0 ≤ (∫ z in left, p z ∂m) + (∫ z in right, p z ∂m) :=
      add_nonneg (integral_nonneg hp) (integral_nonneg hp)
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hs
      (le_add_of_nonneg_right (one_div_nonneg.mpr hj.le))).trans he) hb

end Window
end
end Cusp.StripNorm
