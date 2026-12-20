import FrozenRows
import GraphCompression
import FrozenGraph

/-!
# Compatibility and slope rows at the actual graph

The compatibility row follows by commuting the label and transverse
derivatives of the state potential. For the slope row we differentiate
the position equation. The state variation of the drift stays in the
source, while the remaining variation gives the scalar in the row.
-/

namespace Cusp.StripNorm.Frozen
open Frame Chain

theorem separate_compat {E : Type*} [AddCommGroup E] {w p r j g : E}
    (h : w = p + r + j + g) : g = w - p - r - j := by
  rw [h]
  abel

theorem separate_slope {w L d J v s : ℝ} (h : w = L + d - J * (v + s)) :
    L - J * v = w - d + J * s := by
  rw [h]
  ring

variable {ι κ D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

theorem compat_eq (h : AtPoint e t a y b q r φ l U A U₀ S x) (i : ι) :
    (forcing b (q x)).2.1 i = (principal b t a y (site e q x)).2.1 i := by
  have hc := h.evolution.toCompatible
  have hw := hc.compat i
  rw [hc.state, hc.state, hc.geometry] at hw
  exact separate_compat hw

theorem slope_eq (h : AtPoint e t a y b q r φ l U A U₀ S x) (i : ι) :
    (forcing b (q x)).2.2 i = (principal b t a y (site e q x)).2.2 i := by
  have hc := h.evolution.toCompatible
  let k := fun z => (q z).2.1.2 i
  have hd := hasFDerivAt_pi'.mp hc.graph_at.hasFDerivAt.snd.fst.snd i
  have hk (j : κ) : mixed e [j] k x = (G ι E (mixed e [j] q x)).2 i :=
    DFunLike.congr_fun hd.fderiv (e j)
  have he := FromGraph.transport_K (K := k) hc.potential hc.graph_at.snd.fst.fst
    hd.differentiableAt hc.speed_at hc.sigma_at hc.phi_a (hc.phi_y i) h.evolution.phi_t
  rw [hk t, hk a, hc.speed_y i, sigma_split h (y i), hc.transverse i] at he
  simp only [hc.geometry] at he
  exact separate_slope he

theorem compat_zero (h : AtPoint e t a y b q r φ l U A U₀ S x) :
    (residual b t a y (site e q x)).2 = 0 := by
  apply Prod.ext
  · funext i
    exact sub_eq_zero.mpr (compat_eq h i)
  · funext i
    exact sub_eq_zero.mpr (slope_eq h i)

end Cusp.StripNorm.Frozen
