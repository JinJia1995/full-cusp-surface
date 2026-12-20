import PairCore
import CentralIntegrable
import FrozenSmooth

/-!
# Integrability of the central graph fields

The vector Q combines two principal rows with a derivative of the
coefficients in the label direction. All these terms depend continuously
on the chart. For the Z and Y squares the pointwise orthogonal splitting
identifies the central density before integration.
-/
namespace Cusp.StripNorm.Window
open MeasureTheory Frame Chain Set Frozen
open scoped ContDiff

variable {κ ι E D Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {d N : ℕ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : ℝ → Ω → D} {q r : D → Q ι E} {φ ψ η : D → ℝ} {χ : Ω → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ τ M H : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
omit [DecidableEq κ] [Fintype κ] [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] in
theorem q_direction_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : κ → D) (a : κ) {Y : Ω → D} (hx : Continuous Y) (G : D → V)
    (hG : ∀ z, ContDiffAt ℝ ∞ G (Y z)) :
    Continuous (fun z => directional e a G (Y z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hd := (((hG z).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := e a))).continuousAt.comp (x := z) hx.continuousAt
  exact hd

include w

omit [DecidableEq κ] in
theorem q_continuous (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) (α : List κ) :
    Continuous (fun z => qField e t a y b q r α (X τ z)) := by
  let u := mixed e α (q-r)
  let c := fun v => b.coeff (q v)
  let site' := fun z => (q (X τ z), fun k => directional e k u (X τ z))
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hq := w.graph.continuous.comp hx
  have hu : ContDiff ℝ ∞ u := Composition.smooth e α w.slab.field
  have hv := hu.continuous.comp hx
  have hs : Continuous site' := hq.prodMk (continuous_pi fun i =>
    (Composition.smooth e [i] hu).continuous.comp hx)
  have hp : Continuous (fun z => principal b t a y (site' z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (principal_smooth (w := site' z) (h z).regular t a y).continuousAt.comp
        (x := z) hs.continuousAt
  have hb (z : Ω) := (w.test.regular _ (w.here τ ht z)).smooth
  have hC (i : ι) : Continuous (fun z => (c (X τ z)).C i) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hc := ((hb z).transverse i).continuousAt.comp (x := z) hq.continuousAt
    exact hc
  have hdM := q_direction_continuous e a hx (fun v => (c v).M) fun z =>
    (hb z).M.comp _ w.graph.contDiffAt
  have hdC (i : ι) := q_direction_continuous e a hx (fun v => (c v).C i) fun z =>
    ((hb z).transverse i).comp _ w.graph.contDiffAt
  have hdV := q_direction_continuous e a hx (fun v => (c v).V) fun z =>
    (hb z).V.comp _ w.graph.contDiffAt
  have hk (i : ι) := (continuous_apply i).comp hv.snd.fst.snd
  have hY (i : ι) := ((continuous_apply i).comp hv.snd.snd.snd).sub
    ((hk i).smul hq.snd.snd.fst)
  have hT : Continuous (fun z => (c (X τ z)).T (column (u (X τ z)))
      (lineChange e t a y b q (X τ z) .a)) :=
    (hdM.clm_apply hv.snd.snd.fst).add (continuous_finset_sum _ fun i _ =>
      ((hdC i).clm_apply (hY i)).sub ((hk i).smul ((hC i).clm_apply hdV)))
  exact (hp.fst.add (continuous_finset_sum _ fun i _ =>
    (hC i).clm_apply ((continuous_apply i).comp hp.snd.fst))).add hT

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] {center : Set Ω}
  {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E} {ν : ℝ}

theorem q_integrable (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) (hc : MeasurableSet center) :
    Integrable (coreQ center d N (μ τ) e t a y b q r (X τ)) m := by
  have hi := Orders.int_combine m (lowWords κ N) (lowPower d t) (μ τ)
    (f := fun α z => ‖qField e t a y b q r α (X τ z)‖ ^ 2)
    (fun α _ => Spatial.integrable_slice m ((w.q_continuous ht h α).norm.pow 2))
  exact hi.indicator hc

theorem zy_integral (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (p : Ω → LowTest.Point f) (g : ∀ z, LowLink e t a y b q r S η (X τ z) ν (p z))
    (hc : MeasurableSet center) (mask : ∀ z, (p z).θ = center.indicator (fun _ => 1) z) :
    let v := fun z => lowColumns e t a y b q r φ ψ S (X τ z) ν (p z)
    (∫ z, coreZY center d N (μ τ) e t b q r S (X τ) z ∂m) =
      (∫ z, ((v z).x (lowWords κ N) (lowPower d t) (μ τ)) ^ 2 ∂m) +
      (∫ z, ((v z).y (lowWords κ N) (lowPower d t) (μ τ)) ^ 2 ∂m) := by
  obtain ⟨ix, iy⟩ := w.central_integrable ht h p g hc mask
  have hg := central_graph h p g mask ψ N
  dsimp only
  rw [← integral_add ix iy]
  exact integral_congr_ae (ae_of_all _ fun z => (hg.pointwise d t (w.slab.pos τ ht).le z).symm)

end Cusp.StripNorm.Window
