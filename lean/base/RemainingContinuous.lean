import PackContinuous
import RemainingColumns

/-!
# Continuity of the highest order source pairings

The source part of the remainder consists of the mixed term, the fine
pairing and the rough pairing. For each pairing we use the continuity
of the column vectors and the corresponding row outputs. This does
not require a topology on the family of jets.
-/

namespace Cusp.TopTest.Jet
open Coupling StripNorm.Frozen

variable {Ω ι E : Type*} [TopologicalSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem test_continuous (j : Ω → Jet ι E)
    (hA : Continuous (fun z => (j z).A))
    (hz : Continuous (fun z => (j z).c.Z (j z).u))
    (hb : ∀ i, Continuous (fun z => Corrected.B (j z).c (j z).u i))
    {v : Ω → E} {w : Ω → ι → E} (hv : Continuous v)
    (hw : ∀ i, Continuous (fun z => w z i)) :
    Continuous (fun z => test (j z).A (j z).c (j z).u (v z) (w z)) :=
  (continuous_const.mul ((hA.clm_apply hz).clm_apply hv)).add
    (continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((hA.clm_apply (hb i)).clm_apply (hw i)))

theorem remaining_of_parts (j : Ω → Jet ι E)
    (hA : Continuous (fun z => (j z).A))
    (hM : Continuous (fun z => (j z).c.M))
    (hC : ∀ i, Continuous (fun z => (j z).c.C i))
    (hR : Continuous (fun z => (j z).c.R))
    (hV : Continuous (fun z => (j z).c.V))
    (hJ : Continuous (fun z => (j z).c.J))
    (hp : Continuous (fun z => ((j z).p : ℝ)))
    (hz : Continuous (fun z => (j z).c.Z (j z).u))
    (hb : ∀ i, Continuous (fun z => Corrected.B (j z).c (j z).u i))
    (hd : Continuous (fun z => (j z).dJ .t))
    (hy : Continuous (fun z => transverse (j z).c (j z).u))
    (hf : Continuous (fun z => pack (j z)))
    (hr : Continuous (fun z => roughPack (j z))) :
    Continuous (fun z => (j z).remaining) := by
  have hm : Continuous (fun z => mixed (j z).A (j z).c (j z).u (j z).p ((j z).dJ .t)) :=
    ((continuous_const.mul hp).mul hd).mul ((hA.clm_apply hz).clm_apply hy)
  have hc (i : ι) : Continuous (fun z => (j z).F.compat i) :=
    (continuous_apply i).comp hf.snd.fst
  have hk (i : ι) : Continuous (fun z => (j z).F.k i) :=
    (continuous_apply i).comp hf.snd.snd
  have hv : Continuous (fun z => imageZ (j z).c (j z).F) :=
    hM.clm_apply (hf.fst.add (continuous_finset_sum _ fun i _ => (hC i).clm_apply (hc i)))
  have hw (i : ι) : Continuous (fun z => imageB (j z).c (j z).F i) :=
    (hM.clm_apply (hc i)).sub ((hk i).smul hR)
  have he (i : ι) : Continuous (fun z => (j z).c.ehat (j z).e i) :=
    ((continuous_apply i).comp hr.snd.fst).sub
      (((continuous_apply i).comp hr.snd.snd).smul hV)
  have hv' : Continuous (fun z => roughZ (j z).c (j z).e) :=
    hJ.smul (continuous_finset_sum _ fun i _ => (hC i).clm_apply (he i))
  have hw' (i : ι) : Continuous (fun z => roughB (j z).c (j z).e i) :=
    hJ.smul (he i)
  exact (hm.add (test_continuous j hA hz hb (w := fun z => imageB (j z).c (j z).F)
    hv hw)).add (test_continuous j hA hz hb (w := fun z => roughB (j z).c (j z).e) hv' hw')

end Cusp.TopTest.Jet

namespace Cusp.StripNorm.Window
open MeasureTheory Frame Set

variable {ι E κ D : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {X : ℝ → Ω → D} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {χ : Ω → ℝ}
  {K : Set (Q ι E)} {M H C t₀ t₁ τ : ℝ} {B : Finset (List κ)} {d N : ℕ}

theorem remaining_continuous
    (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (α : List κ) :
    Continuous (fun z => ((h z).jet ψ α (χ z) (Frozen.rows e t a y b q r (X τ z) α)).remaining) := by
  let j := fun z => (h z).jet ψ α (χ z) (Frozen.rows e t a y b q r (X τ z) α)
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hq := w.graph.continuous.comp hx
  have hA : Continuous (fun z => S (q (X τ z))) :=
    continuous_iff_continuousAt.mpr fun z =>
      (w.metric _ (w.here τ ht z)).continuousAt.comp (x := z) hq.continuousAt
  have hM : Continuous (fun z => (j z).c.M) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hc := (h z).regular.smooth.M.continuousAt.comp (x := z) hq.continuousAt
    exact hc
  have hC (i : ι) : Continuous (fun z => (j z).c.C i) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hc := ((h z).regular.smooth.transverse i).continuousAt.comp (x := z) hq.continuousAt
    exact hc
  have hR : Continuous (fun z => (j z).c.R) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hc := (h z).regular.smooth.R.continuousAt.comp (x := z) hq.continuousAt
    exact hc
  obtain ⟨hz,hb,hd,hy⟩ := w.remaining_columns ht h α
  obtain ⟨hf,hr⟩ := w.packs_continuous ht h α
  exact TopTest.Jet.remaining_of_parts j hA hM hC hR hq.snd.snd.fst hq.snd.fst.fst
    (continuous_const (y := (α.count t : ℝ))) hz hb hd hy hf hr

end Cusp.StripNorm.Window
