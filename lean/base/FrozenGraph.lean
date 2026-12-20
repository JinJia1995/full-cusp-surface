import FrozenRows
import GraphCompression

/-!
# The uncommuted longitudinal row on a physical graph

Differentiating σ = −ℓG separates the part acting on a derivative of U
from the part acting on the derivatives of K, V and W. Substitution
in the longitudinal balance then identifies the forcing and principal
terms used to define the local operator.
-/
namespace Cusp.StripNorm.Frozen

open Frame Normal Column Chain

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Collect the slope and state terms in the differential of the flux. -/
theorem sigma_parts (c : Coeff ι E) (m : Model ι E) (w : Q ι E) :
    -c.ℓ (((m.MU w.1 - ∑ i, (G ι E w).2 i • c.C i) c.V + c.M (H ι E w).1) +
      ∑ i, (m.DU i w.1 (m.W i) + c.D i ((H ι E w).2 i))) =
      sigmaU c m w.1 + c.s (column w) := by
  simp only [sigmaU, Coeff.s, column, G_apply, H_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Finset.sum_add_distrib,
    map_add, map_sub, map_sum, map_smul, smul_eq_mul, mul_comm]
  abel

variable [DecidableEq ι] {b : Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

/-- Differentiate the speed of the actual graph in any given direction. -/
theorem sigma_split (h : AtPoint e t a y b q r φ l U A U₀ S x) (k : κ) :
    mixed e [k] (fun z => (b.coeff (q z)).σ) x =
      sigmaU (b.coeff (q x)) (b.model (q x)) (mixed e [k] q x).1 +
        (b.coeff (q x)).s (column (mixed e [k] q x)) := by
  have hd := ((FromGraph.Compatible.flux_smooth h.regular).differentiableAt
    (by simp)).hasFDerivAt.comp x h.evolution.toCompatible.graph_at.hasFDerivAt
  have he : mixed e [k] (fun z => (b.coeff (q z)).σ) x =
      -(b.coeff (q x)).ℓ (fderiv ℝ (FromGraph.Compatible.flux b) (q x) (mixed e [k] q x)) :=
    DFunLike.congr_fun (b.ℓ.hasFDerivAt.comp x hd).neg.fderiv (e k)
  rw [he, FromGraph.Compatible.flux_derivative h.regular h.evolution.shifted]
  exact sigma_parts _ _ _

omit [DecidableEq ι] in
theorem v_parts (c : Coeff ι E) (m : Model ι E) (v : Dir ι → Data ι E)
    (hv : c.J • c.along (fun ν => (v ν).v) + c.M (v .a).v +
      c.J • (∑ i, c.D i (v (.y i)).v) + (∑ i, c.C i (Normal.slope c (v (.y i)).k)) +
      (sigmaU c m (c.R + c.J • c.V) + c.s (v .a)) • c.R -
      c.J • (∑ i, (sigmaU c m (m.W i) + c.s (v (.y i))) • c.Ri i) = sourceV c m) :
    sourceV c m - sigmaU c m (c.R + c.J • c.V) • c.R +
      c.J • (∑ i, sigmaU c m (m.W i) • c.Ri i) - (rowError c v).v = 0 := by
  rw [← hv]
  simp only [rowError, Normal.slope, add_smul, Finset.sum_add_distrib, smul_add]
  abel

/-- The first component of the frozen residual vanishes without
projecting away the characteristic component of the equation. -/
theorem v_zero (h : AtPoint e t a y b q r φ l U A U₀ S x) :
    (residual b t a y (site e q x)).1 = 0 := by
  have hc := h.evolution.toCompatible
  have ha := sigma_split h a
  rw [hc.normal_state] at ha
  have hy (i : ι) : mixed e [y i] (fun z => (b.coeff (q z)).σ) x =
      sigmaU (b.coeff (q x)) (b.model (q x)) ((b.model (q x)).W i) +
        (b.coeff (q x)).s (column (mixed e [y i] q x)) := by
    rw [sigma_split h, hc.transverse]
    rfl
  have hv := h.evolution.v_equation
  simp only [FromGraph.VRow, FromGraph.jet, hc.state, hc.geometry, ha, hy] at hv
  exact v_parts (b.coeff (q x)) (b.model (q x)) (slopes t a y (site e q x)) hv

end Cusp.StripNorm.Frozen
