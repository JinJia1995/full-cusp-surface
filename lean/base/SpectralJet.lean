import CoreData
import CoreGain
import EntryChart
import UniformTest

/-!
# Continuity and identification of the physical first jet

The state and the transverse slopes depend only on the physical first
jet and a nonzero longitudinal derivative. We first prove their continuity
without using the polarization. Once this pair belongs to the projection
of the tested set, regularity of the polarization gives continuity of the
whole graph. On a regular prefix, uniqueness of the scalar root identifies
the resulting graph with the one used in the energy estimates.
-/
namespace Cusp.StripNorm
open Set Frame Chain FromGraph Normal SimpleWave Strip
open scoped ContDiff
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {Φ : D → ℝ} {U : D → E} {x : D}

theorem level_uk_continuousAt [Fintype κ]
    (hΦ : ContDiff ℝ ∞ Φ) (hU : ContDiff ℝ ∞ U)
    (pos : 0 < branchSlope e a l b U x (Φ x)) :
    ContinuousAt (fun p => Symbols.uk (levelGraph e a y l b U Φ p)) x := by
  let f := physicalJet e U ∘ graphMap e a l Φ
  have hf : ContDiffAt ℝ ∞ f x := (level_jet_smooth e a l hΦ hU).contDiffAt
  have den : b.ℓ ((f x).2 a) ≠ 0 := pos.ne'
  have hl (i : κ) : ContDiffAt ℝ ∞ (fun z => b.ℓ ((f z).2 i)) x :=
    b.ℓ.contDiff.contDiffAt.comp x (contDiffAt_pi.mp hf.snd i)
  have hk (i : ι) : ContDiffAt ℝ ∞ (fun z => entrySlope a y b (f z) i) x :=
    ((hl (y i)).div (hl a) den).neg
  have hK : ContDiffAt ℝ ∞ (fun z => entrySlope a y b (f z)) x := contDiffAt_pi.mpr hk
  exact (hf.fst.prodMk hK).continuousAt

variable [DecidableEq ι] {K : Set (Q ι E)} {M H : ℝ}

theorem UniformTest.levelGraph_continuousAt [Fintype κ] (test : UniformTest b S K M H)
    (hΦ : ContDiff ℝ ∞ Φ) (hU : ContDiff ℝ ∞ U)
    (pos : 0 < branchSlope e a l b U x (Φ x))
    (mem : Symbols.uk (levelGraph e a y l b U Φ x) ∈ Symbols.uk '' K) :
    ContinuousAt (levelGraph e a y l b U Φ) x := by
  obtain ⟨q,hq,he⟩ := mem
  have hr := (test.regular q hq).R
  rw [he] at hr
  exact (levelGraph_smooth hΦ.contDiffAt hU pos hr).continuousAt

variable {t₀ s Tmax R : ℝ} {n : ℕ} {lo up : Point n}
  {ax : Axes e t a y θ l lo up R} {C : Corridor}
  {h : SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ s}
  {g : GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}

theorem OnCorridor.levelGraph_eq (align : OnCorridor C U h) (ok : Realizes h g)
    (τ : ℝ) (ht : τ ∈ Icc t₀ s) (z : Icc lo up) (hU : ContDiff ℝ ∞ U)
    (root : InnerRoot (branchLabel e a l b U₀ U (ax.point τ z)) (C.m τ) (C.M τ)
      (l (ax.point τ z)) (Φ (ax.point τ z))) :
    levelGraph e a y l b U Φ (ax.point τ z) = g.q (ax.point τ z) := by
  have hg := (align.root ok τ ht z).1
  have same : Φ (ax.point τ z) = g.φ (ax.point τ z) :=
    hg.2.2 _ (Ioo_subset_Icc_self root.1) root.2.1
  have ha := g.eqn τ (by rw [ok.stop]; exact ht) z
  have hu : g.U = U := ok.physical.trans align.1
  have smooth : ContDiff ℝ ∞ g.U := hu.symm ▸ hU
  have recov := (ha.chart.entry_recover ha.position smooth).eq_of_nhds
  rw [hu] at recov
  rw [recov]
  simp only [levelGraph,Function.comp_apply,graphMap,same]

end
end Cusp.StripNorm
