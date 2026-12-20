import LowBalance
import JointEnergy

/-!
# Integrability of the two central squares

The selected multiplier jets need not depend measurably on the point.
The form and the polarization at the center of each jet coincide with
continuous fields on the graph. They determine the orthogonal projection.
Its squared length gives the first central square after multiplication
by the indicator. Subtraction from the full central density gives the
second square.
-/

namespace Cusp.StripNorm

open MeasureTheory Chain Frame Set
open scoped ContDiff
noncomputable section

variable {E Ω T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Ω] [TopologicalSpace T] {f : Coercive.Family T E}

/-- The denominator is strictly positive because the polarization is
nonzero. Continuity of the parameter k itself is unnecessary. -/
theorem projected_square_continuous {k : Ω → T} {u : Ω → E}
    (hA : Continuous (fun z => f.A (k z))) (hR : Continuous (fun z => f.R (k z)))
    (hu : Continuous u) :
    Continuous (fun z => f.sq (k z) (f.perp (k z) (u z))) := by
  have hden (z : Ω) : f.A (k z) (f.R (k z)) (f.R (k z)) ≠ 0 :=
    (f.pos _ _ (f.nonzero _)).ne'
  have hr := ((hA.clm_apply hR).clm_apply hu).div ((hA.clm_apply hR).clm_apply hR) hden
  have hv : Continuous (fun z => f.perp (k z) (u z)) := hu.sub (hr.smul hR)
  exact (hA.clm_apply hv).clm_apply hv

variable {ι κ D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {q r : D → Q ι E}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}

/-- Continuity of Z before selecting its orthogonal component. -/
theorem graph_column_continuous {Y : Ω → D} (e : κ → D) (α : List κ)
    (hY : Continuous Y) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hb : ∀ z, b.RegularAt (q (Y z))) :
    Continuous (fun z => (b.coeff (q (Y z))).Z (column (mixed e α (q-r) (Y z)))) := by
  let c := fun z => b.coeff (q (Y z))
  let w := fun z => mixed e α (q-r) (Y z)
  have hw : Continuous w := (Composition.smooth e α (hq.sub hr)).continuous.comp hY
  have ht := hq.continuous.comp hY
  have hM : Continuous (fun z => (c z).M) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hm := (hb z).smooth.M.continuousAt.comp (x := z) ht.continuousAt
    exact hm
  have hC (i : ι) : Continuous (fun z => (c z).C i) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hc := ((hb z).smooth.transverse i).continuousAt.comp (x := z) ht.continuousAt
    exact hc
  have hy (i : ι) : Continuous (fun z => (c z).Y (column (w z)) i) :=
    ((continuous_apply i).comp hw.snd.snd.snd).sub
      (((continuous_apply i).comp hw.snd.fst.snd).smul ht.snd.snd.fst)
  exact (hM.clm_apply hw.snd.snd.fst).add
    (continuous_finset_sum _ fun i _ => (hC i).clm_apply (hy i))

variable [Fintype κ] [DecidableEq κ] {e : κ → D} {t a : κ} {y : ι → κ}
  {φ ψ η : D → ℝ} {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K : Set (Q ι E)} {M H C t₀ t₁ τ ν : ℝ} {B : Finset (List κ)} {d N : ℕ}
  [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {X : ℝ → Ω → D} {χ : Ω → ℝ} {center : Set Ω}

set_option maxHeartbeats 900000 in
/-- Both square integrals in the lower order budget exist on a slice.
Only the central set needs a measurability assumption. -/
theorem Window.central_integrable
    (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (p : Ω → LowTest.Point f) (g : ∀ z, LowLink e t a y b q r S η (X τ z) ν (p z))
    (hc : MeasurableSet center) (mask : ∀ z, (p z).θ = center.indicator (fun _ => 1) z) :
    let v := fun z => lowColumns e t a y b q r φ ψ S (X τ z) ν (p z)
    Integrable (fun z => ((v z).x (lowWords κ N) (lowPower d t) (μ τ)) ^ 2) m ∧
      Integrable (fun z => ((v z).y (lowWords κ N) (lowPower d t) (μ τ)) ^ 2) m := by
  let v := fun z => lowColumns e t a y b q r φ ψ S (X τ z) ν (p z)
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hq := w.graph.continuous.comp hx
  have hb (z : Ω) := w.test.regular _ (w.here τ ht z)
  have hs (z : Ω) := (w.metric _ (w.here τ ht z)).continuousAt
  have hA : Continuous (fun z => f.A (p z).j.k) := by
    rw [show (fun z => f.A (p z).j.k) = (fun z => S (q (X τ z))) from
      funext fun z => (g z).center.2.1]
    exact continuous_iff_continuousAt.mpr fun z => (hs z).comp (x := z) hq.continuousAt
  have hR : Continuous (fun z => f.R (p z).j.k) := by
    rw [show (fun z => f.R (p z).j.k) = (fun z => (b.coeff (q (X τ z))).R) from
      funext fun z => (g z).polarization]
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hr := (hb z).smooth.R.continuousAt.comp (x := z) hq.continuousAt
    exact hr
  have hm := (w.slab.pos τ ht).le
  have ip (α : List κ) : Integrable (fun z => (v z).p.x2 ((v z).Z α)) m := by
    let u := fun z => f.sq (p z).j.k (f.perp (p z).j.k ((v z).Z α))
    have hu : Continuous u := projected_square_continuous (f := f) (k := fun z => (p z).j.k)
      (u := fun z => (v z).Z α) hA hR (graph_column_continuous e α hx w.graph w.ref hb)
    refine ((Spatial.integrable_slice m hu).indicator hc).congr (ae_of_all _ fun z => ?_)
    change center.indicator u z = (p z).θ * u z
    rw [mask]
    by_cases hz : z ∈ center
    · rw [indicator_of_mem hz, indicator_of_mem hz, one_mul]
    · rw [indicator_of_not_mem hz, indicator_of_not_mem hz, zero_mul]
  have ix : Integrable (fun z => ((v z).x (lowWords κ N) (lowPower d t) (μ τ)) ^ 2) m := by
    have iw := Orders.int_combine m (lowWords κ N) (lowPower d t) (μ τ)
      (f := fun α z => (v z).p.x2 ((v z).Z α)) (fun α _ => ip α)
    exact iw.congr (ae_of_all _ fun z => ((v z).xsq _ _ _ hm).symm)
  have it : Integrable (centralDensity μ d N e t X q r b S τ) m := by
    unfold centralDensity
    exact Orders.int_combine m _ _ _ fun α _ =>
      Spatial.integrable_slice m (centralSquare_continuous e α hx w.graph w.ref hb hs)
  have hg := central_graph h p g mask ψ N
  refine ⟨ix, ((it.indicator hc).sub ix).congr (ae_of_all _ fun z => ?_)⟩
  have he : ((v z).x (lowWords κ N) (lowPower d t) (μ τ)) ^ 2 +
      ((v z).y (lowWords κ N) (lowPower d t) (μ τ)) ^ 2 =
      center.indicator (centralDensity μ d N e t X q r b S τ) z :=
    hg.pointwise d t hm z
  exact (congrArg (fun u => u - ((v z).x (lowWords κ N) (lowPower d t) (μ τ)) ^ 2)
    he.symm).trans (add_sub_cancel_left _ _)

end
end Cusp.StripNorm
