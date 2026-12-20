import JointEnergy
import RoughMeasure
import RoughOperator

/-!
# Continuity of the two source arrays on a fixed slice

Both principal rows use the graph value and the first derivatives of
the commuted difference. The local correction uses the first derivatives
of the graph itself. Its continuity follows by differentiating the smooth
residual in the state variables.
-/

namespace Cusp.StripNorm.Window
open Set MeasureTheory Frame Chain Frozen
open scoped ContDiff

variable {κ ι E D Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {d N : ℕ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : ℝ → Ω → D} {q r : D → Q ι E} {φ ψ η : D → ℝ} {χ : Ω → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ τ M H : ℝ}

theorem packs_continuous
    (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (α : List κ) :
    Continuous (fun z => pack ((h z).jet ψ α (χ z) (rows e t a y b q r (X τ z) α))) ∧
    Continuous (fun z => roughPack ((h z).jet ψ α (χ z) (rows e t a y b q r (X τ z) α))) := by
  let u := mixed e α (q-r)
  let W (v : D → Q ι E) (z : Ω) : Site κ ι E :=
    (q (X τ z), fun i => directional e i v (X τ z))
  have hX : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hu : ContDiff ℝ ∞ u := Composition.smooth e α w.slab.field
  have hW (v : D → Q ι E) (hv : ContDiff ℝ ∞ v) : Continuous (W v) :=
    (w.graph.continuous.comp hX).prodMk (continuous_pi fun i =>
      (Composition.smooth e [i] hv).continuous.comp hX)
  have hb (z : Ω) := w.test.regular _ (w.here τ ht z)
  have hp : Continuous (fun z => principal b t a y (W u z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (principal_smooth (w := W u z) (hb z) t a y).continuousAt.comp (x := z)
        (hW u hu).continuousAt
  have hR : Continuous (fun z => roughPrincipal b t a y (W u z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (roughPrincipal_smooth (w := W u z) (hb z) t a y).continuousAt.comp (x := z)
        (hW u hu).continuousAt
  have hd : Continuous (fun z => fderiv ℝ (residual b t a y) (W q z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((residual_smooth (w := W q z) (hb z) t a y).fderiv_right (m := ∞)
        (by simp)).continuousAt.comp (x := z) (hW q w.graph).continuousAt
  have hv := hu.continuous.comp hX
  have hL := hd.clm_apply ((injectState κ ι E).continuous.comp hv.snd.snd)
  have hJ := (Composition.smooth e [t] w.graph.snd.fst.fst).continuous.comp hX
  have hcount := (continuous_const (y := -(α.count t : ℝ))).mul hJ
  exact ⟨(((hp.fst.sub (hcount.smul hv.snd.snd.fst)).sub hL.fst).prodMk
    (hp.snd.sub hL.snd)), hR⟩

end Cusp.StripNorm.Window
