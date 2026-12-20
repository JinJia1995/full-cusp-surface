import GeoDivergence

/-!
# Integrating the spatial divergence on a strip

The transverse integration rule applies to tests that agree on paired
faces of a period cell. The normal rule allows arbitrary tests since
the cutoff vanishes on the label faces. Apply the rules componentwise
to the geometric and state fluxes. Only the normal components survive,
both paired with the derivative of the squared cutoff.
-/

namespace Cusp.StripNorm
open MeasureTheory Set Chain Frame Column
open scoped ContDiff
noncomputable section

variable {κ ι D Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup D] [NormedSpace ℝ D]

structure StripIntegration (m : Measure Ω) (e : κ → D) (a : κ) (y : ι → κ)
    (X : ℝ → Ω → D) (χ cut : Ω → ℝ) (t₀ t₁ : ℝ) (face : ι → Ω → Ω → Prop) : Prop where
  normal : ∀ τ ∈ Icc t₀ t₁, ∀ f : D → ℝ, (∀ z, ContDiffAt ℝ 1 f (X τ z)) →
    (∫ z, χ z ^ 2 * directional e a f (X τ z) ∂m) = -(∫ z, cut z * f (X τ z) ∂m)
  transverse : ∀ τ ∈ Icc t₀ t₁, ∀ i : ι, ∀ f : D → ℝ,
    (∀ z, ContDiffAt ℝ 1 f (X τ z)) → (∀ z v, face i z v → f (X τ z) = f (X τ v)) →
    (∫ z, χ z ^ 2 * directional e (y i) f (X τ z) ∂m) = 0

variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] [Fintype ι]
  {e : κ → D} {t a : κ} {y : ι → κ} {X : ℝ → Ω → D} {χ cut : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {face : ι → Ω → Ω → Prop}

theorem StripIntegration.integrate_flux (law : StripIntegration m e a y X χ cut t₀ t₁ face)
    (hχ : Continuous χ) (hcut : Continuous cut) (ht : τ ∈ Icc t₀ t₁)
    (hx : Continuous (X τ)) (F : Dir ι → D → ℝ)
    (hf : ∀ ν z, ContDiffAt ℝ 1 (F ν) (X τ z))
    (hp : ∀ i z v, face i z v → F (.y i) (X τ z) = F (.y i) (X τ v)) :
    let f := fun z => χ z ^ 2 * (directional e a (F .a) (X τ z) +
      ∑ i, directional e (y i) (F (.y i)) (X τ z))
    let g := fun z => cut z * F .a (X τ z)
    Integrable f m ∧ Integrable g m ∧ (∫ z, f z ∂m) = -(∫ z, g z ∂m) := by
  have ha := Cusp.Spatial.integrable_slice m ((hχ.pow 2).mul
    (directional_continuous_chart e a hx (hf .a)))
  have hy (i : ι) := Cusp.Spatial.integrable_slice m ((hχ.pow 2).mul
    (directional_continuous_chart e (y i) hx (hf (.y i))))
  have hg : Continuous (fun z => F .a (X τ z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hf .a z).continuousAt.comp (x := z) hx.continuousAt
  have hs := integrable_finset_sum Finset.univ (fun i _ => hy i)
  dsimp only
  simp only [mul_add, Finset.mul_sum]
  refine ⟨ha.add hs, Cusp.Spatial.integrable_slice m (hcut.mul hg), ?_⟩
  rw [integral_add ha hs, integral_finset_sum _ (fun i _ => hy i),
    law.normal τ ht _ (hf .a)]
  simp only [fun i => law.transverse τ ht i _ (hf (.y i)) (hp i), Finset.sum_const_zero, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ} {d N : ℕ} {K : Set (Q ι E)}
  {B : Finset (List κ)} {C M H : ℝ}

/-- Matching traces of the smooth graph and the differentiated difference.
No condition on the symmetrizer or on a specific flux is imposed here. -/
structure Periodic (face : ι → Ω → Ω → Prop) (e : κ → D) (q r : D → Q ι E)
    (X : ℝ → Ω → D) (t₀ t₁ : ℝ) : Prop where
  graph : ∀ τ ∈ Icc t₀ t₁, ∀ i z v, face i z v → q (X τ z) = q (X τ v)
  field : ∀ τ ∈ Icc t₀ t₁, ∀ i z v, face i z v → ∀ α : List κ,
    mixed e α (q-r) (X τ z) = mixed e α (q-r) (X τ v)

theorem Window.integrate_divergence
    (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
    (law : StripIntegration m e a y X χ cut t₀ t₁ face)
    (periodic : Periodic face e q r X t₀ t₁) (hcut : Continuous cut)
    (ht : τ ∈ Icc t₀ t₁) (α : List κ) :
    (∫ z, χ z ^ 2 * chartDivergence e t a y q r b S α (X τ z) ∂m) =
      -(∫ z, cut z * (chartFlux e q r b S α .a (X τ z) +
        chartGeoFlux e q r b S α .a (X τ z)) ∂m) := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hb (z : Ω) := w.test.regular _ (w.here τ ht z)
  have hs (z : Ω) := w.metric _ (w.here τ ht z)
  have hj (z : Ω) : (q (X τ z)).2.1.1 ≠ 0 := by
    rw [w.spacing τ ht z]
    exact (w.slab.jpos τ ht z).ne'
  obtain ⟨ig,ibg,hg⟩ := law.integrate_flux w.cutoff hcut ht hx (chartGeoFlux e q r b S α)
    (fun ν z => chartGeoFlux_smooth e α ν w.graph w.ref (hb z) (hs z))
    (fun i z v hz => by
      unfold chartGeoFlux
      rw [periodic.graph τ ht i z v hz, periodic.field τ ht i z v hz α])
  obtain ⟨if₀,ibf,hf⟩ := law.integrate_flux w.cutoff hcut ht hx (chartFlux e q r b S α)
    (fun ν z => chartFlux_smooth e α ν w.graph w.ref (hb z) (hs z) (hj z))
    (fun i z v hz => by
      unfold chartFlux
      rw [periodic.graph τ ht i z v hz, periodic.field τ ht i z v hz α])
  unfold chartDivergence
  simp only [direction, mul_add]
  simp only [mul_add] at ig if₀ hg hf
  rw [integral_add ig if₀, integral_add ibf ibg, hg, hf, neg_add_rev]

end
end Cusp.StripNorm
