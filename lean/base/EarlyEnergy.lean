import EarlyJets
import SliceNorm

/-!
# Spatial energy up to the entrance time

The initial perturbation can travel at most ν times the entrance time.
On a fixed cylinder containing this region we add the estimate for the
difference of the spatial derivatives to a bound for the derivatives of
the reference solution. Outside the cylinder the two germs agree. The
same constant therefore works for all the perturbed fields.
-/
namespace Cusp.Reg
open Set Filter SimpleWave Strip StripNorm Normal Entry Chain Weights MeasureTheory
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {g V : D → E} {ν P D₀ η : ℝ}

theorem Geometry.early_energy [CompleteSpace E] (geo : Geometry ax pre b A ν)
    (href : Segment ax pre g pre.stop V)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    (left : pre.lo ax.k < P-(D₀+ν*pre.stop)) (right : P+(D₀+ν*pre.stop) < pre.up ax.k)
    (hN : 2*sob (n+1)+1 + sob (n+1) ≤ N) (hη : 0 < η)
    (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m]
    (base : D → E) (sb : ContDiff ℝ ∞ base) (A₀ : ℝ)
    (finite : ∀ v ∈ Icc 0 pre.stop, Integrable (fun z =>
      spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder v z)) m)
    (total : ∀ v ∈ Icc 0 pre.stop,
      (∫ z, spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder v z) ∂m) ≤ A₀) :
    ∃ B : ℝ, ∀ {f U : D → E}, (∀ x, θ x = 0 → D₀ ≤ |l x-P| → f x = g x) →
      Segment ax pre f pre.stop U → EarlyControl ax pre U V η →
      ∀ v ∈ Icc 0 pre.stop, SliceBound ax m base pre.sys.W U v B := by
  let d := max 1 ((D₀+ν*pre.stop)/3)
  have radius : D₀+ν*pre.stop ≤ 3*d := by
    linarith only [show (D₀+ν*pre.stop)/3 ≤ d from le_max_right _ _]
  obtain ⟨M,_,jets⟩ := geo.early_jets href widths left right hN hη
  obtain ⟨C,_,_,profile⟩ := center_mass ax m 0 pre.stop P d V href.tube.smooth
  obtain ⟨B,bound⟩ := slice_norm ax m 0 pre.stop P d base sb (M+C) A₀
  refine ⟨B,?_⟩
  intro f U outside seg control v hv
  have agree (z) (hz : z ∉ centerSet lo up P d) : U =ᶠ[𝓝 (ax.cylinder v z)] V :=
    geo.early_exterior href outside seg v hv z (radius.trans_lt (lt_of_not_ge hz))
  have cont : Continuous (ax.cylinder v) :=
    ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨?_,integrable_of_exterior e t _ m _ cont _ _ _ seg.tube.smooth href.tube.smooth
    sb (center_compact lo up P d) agree (finite v hv),?_⟩
  · intro z
    exact (seg.tube.phys _ (by rw [(ax.cylinder_coord v z).1]; exact hv)).1
  · apply bound v hv U V seg.tube.smooth href.tube.smooth agree (finite v hv) (total v hv)
    intro z hz α hα
    have diff := jets outside seg control v hv z α hα
    refine le_trans ?_ (add_le_add diff (profile v hv z hz α hα))
    simpa only [sub_add_cancel] using norm_add_le
      (mixed e α U (ax.cylinder v z) - mixed e α V (ax.cylinder v z))
      (mixed e α V (ax.cylinder v z))

end Cusp.Reg
