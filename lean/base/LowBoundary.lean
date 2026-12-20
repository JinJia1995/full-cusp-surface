import LowCollar
import CollarIntegral
import LowSpatialSmooth

/-!
# The integrated normal flux at lower orders

The uncorrected transverse column has no inverse spacing. The ordinary
derivative squares on the two collars therefore suffice without a
lower spacing bound. We give both the compactness bound for the
multiplier on one window and the bound shared by all windows satisfying
the smallness condition.
-/

namespace Cusp.StripNorm.Window
open MeasureTheory Set Chain Frame
open scoped ContDiff

variable {κ ι D E Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω} {left right : Set Ω}
  {X : ℝ → Ω → D} {χ : Ω → ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ} {d N : ℕ}
  {K : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ τ M H Q₀ : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem lower_normal_flux_continuous (ht : τ ∈ Icc t₀ t₁) (α : List κ)
    (hη : ∀ z, ContDiffAt ℝ 1 η (X τ z)) :
    Continuous (fun z => chartLower e q r b S η α .a (X τ z) +
      chartGeoFlux e q r b S α .a (X τ z)) := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hk := w.here τ ht z
  have hb := w.test.regular _ hk
  have hs := w.metric _ hk
  exact ((chartLower_smooth e α .a w.graph w.ref hb hs (hη z)).add
    (chartGeoFlux_smooth e α .a w.graph w.ref hb hs)).continuousAt.comp hx.continuousAt

theorem multiplier_half (τ : ℝ) (ht : τ ∈ Icc t₀ t₁) (z : Ω) :
    |η (X τ z)| ≤ 1 / 2 := by
  have hm := w.test.major
  have hh : 1 ≤ H ^ 2 := one_le_pow₀ w.test.metric
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  calc
    _ ≤ η (X τ z) ^ 2 * M := le_mul_of_one_le_right (sq_nonneg _) hm
    _ ≤ η (X τ z) ^ 2 * M * H ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (zero_le_one.trans hm)) hh
    _ ≤ 1 / 4 := w.small τ ht z
    _ = _ := by norm_num

variable [CompactSpace Ω]

theorem multiplier_bound (hη : ∀ τ ∈ Icc t₀ t₁, ∀ z, ContDiffAt ℝ 1 η (X τ z)) :
    ∃ Q₀ : ℝ, 0 ≤ Q₀ ∧ ∀ τ ∈ Icc t₀ t₁, ∀ z, |η (X τ z)| ≤ Q₀ := by
  have hc : ContinuousOn (η ∘ Function.uncurry X) (Icc t₀ t₁ ×ˢ (univ : Set Ω)) :=
    fun p hp => ((hη p.1 hp.1 p.2).continuousAt.comp
      (x := p) w.slab.chart.continuousAt).continuousWithinAt
  obtain ⟨R,hR⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨max 0 R, le_max_left _ _, ?_⟩
  intro τ ht z
  rw [← Real.norm_eq_abs]
  exact (hR (τ,z) ⟨ht,mem_univ _⟩).trans (le_max_right _ _)

variable [FiniteDimensional ℝ E] [Fintype κ] [DecidableEq κ] [BorelSpace Ω] [IsFiniteMeasure m]

theorem lower_collar_bound_of_bound (hk : IsCompact K)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (cut : Ω → ℝ) (hcut : Continuous cut) (off : ∀ z, z ∉ left ∪ right → cut z = 0)
    (hη : ∀ τ ∈ Icc t₀ t₁, ∀ z, ContDiffAt ℝ 1 η (X τ z))
    (hQ : ∀ τ ∈ Icc t₀ t₁, ∀ z, |η (X τ z)| ≤ Q₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ ∈ Icc t₀ t₁, ∀ ε : ℝ,
      (∫ z in left, plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ z ∂m) +
        (∫ z in right, plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ z ∂m) ≤ ε ^ 2 →
      ∀ α : List κ, α.length ≤ N →
        (∫ z, cut z * (chartLower e q r b S η α .a (X τ z) +
          chartGeoFlux e q r b S α .a (X τ z)) ∂m) ≤ D * ε ^ 2 := by
  obtain ⟨L,hL₀,hflux⟩ := w.test.lower_collar_flux hk w.metric Q₀ e
  obtain ⟨R,hR₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcut.continuousOn
  have hb : 0 ≤ max 0 R * L := mul_nonneg (le_max_left _ _) hL₀
  refine ⟨max 0 R * L, hb, ?_⟩
  intro τ ht ε he α hn
  let p := plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ
  have hp : ∀ z, 0 ≤ p z := fun _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (base_nonneg _ _) (state_nonneg _)
  have hi := Cusp.Spatial.integrable_slice m
    (hcut.mul (w.lower_normal_flux_continuous ht α (hη τ ht)))
  have ip : Integrable p m := Cusp.Spatial.integrable_slice m (w.plain_cont τ)
  refine (collar_dominated hb hi ip hp hL hR (fun z hz => by rw [off z hz, zero_mul])
    ?_).trans (mul_le_mul_of_nonneg_left he hb)
  intro z _
  have hf := hflux q r φ ψ η α _ (w.here τ ht z) (hQ τ ht z)
  have hc : |cut z| ≤ max 0 R := by
    rw [← Real.norm_eq_abs]
    exact (hR₀ z (mem_univ _)).trans (le_max_right _ _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_assoc]
  refine mul_le_mul hc (hf.trans (mul_le_mul_of_nonneg_left ?_ hL₀))
    (abs_nonneg _) (le_max_left _ _)
  exact Finset.single_le_sum (f := fun β => base (mixed e β (q-r) (X τ z))
    (mixed e β (φ-ψ) (X τ z)) + state (mixed e β (q-r) (X τ z)))
    (fun _ _ => add_nonneg (base_nonneg _ _) (state_nonneg _)) (mem_words.mpr hn)

theorem lower_collar_bound (hk : IsCompact K)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (cut : Ω → ℝ) (hcut : Continuous cut) (off : ∀ z, z ∉ left ∪ right → cut z = 0)
    (hη : ∀ τ ∈ Icc t₀ t₁, ∀ z, ContDiffAt ℝ 1 η (X τ z)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ ∈ Icc t₀ t₁, ∀ ε : ℝ,
      (∫ z in left, plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ z ∂m) +
        (∫ z in right, plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ z ∂m) ≤ ε ^ 2 →
      ∀ α : List κ, α.length ≤ N →
        (∫ z, cut z * (chartLower e q r b S η α .a (X τ z) +
          chartGeoFlux e q r b S α .a (X τ z)) ∂m) ≤ D * ε ^ 2 := by
  obtain ⟨Q₀,_,hQ⟩ := w.multiplier_bound hη
  exact w.lower_collar_bound_of_bound hk hL hR cut hcut off hη hQ

end Cusp.StripNorm.Window
