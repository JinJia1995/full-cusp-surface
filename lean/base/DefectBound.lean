import TopMatch
import UniformTest

/-!
# Order-independent bound on derivatives of the top flux matrices

First differentiate each symmetrized matrix on the state space. A compact
bound for the sum of these operator norms is independent of the graph.
On a coordinate line it is multiplied by the first derivative of the
graph. Comparing the metric with the squared norm then gives the same
constant for every word and every vector tested against the matrix.
-/
namespace Cusp.StripNorm
open Frame Chain Column ColumnFlux
open scoped ContDiff
noncomputable section

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def derivativeNorm (F : X → Y) (x : X) := ‖fderiv ℝ F x‖

theorem derivativeNorm_nonneg (F : X → Y) (x : X) : 0 ≤ derivativeNorm F x :=
  norm_nonneg _

theorem derivativeNorm_continuous {F : X → Y} {x : X} (hf : ContDiffAt ℝ 1 F x) :
    ContinuousAt (derivativeNorm F) x :=
  (hf.fderiv_right (m := 0) (by simp)).continuousAt.norm

theorem derivativeNorm_bound (F : X → Y) (x : X) {w : X} {B : ℝ} (hw : ‖w‖ ≤ B) :
    ‖fderiv ℝ F x w‖ ≤ derivativeNorm F x * B :=
  ((fderiv ℝ F x).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

end

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K : Set (Q ι E)} {M H B CD : ℝ}

def fluxMatrix (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (ν : Dir ι) (z : Q ι E) := matrix (b.coeff z) (S z) ν

set_option maxHeartbeats 800000 in
theorem fluxMatrix_smooth {z : Q ι E} (hb : b.RegularAt z) (hs : ContDiffAt ℝ 1 S z)
    (ν : Dir ι) : ContDiffAt ℝ 1 (fluxMatrix b S ν) z := by
  have hc := hb.smooth
  have hp : ContDiffAt ℝ ∞ (fun w => principal (b.coeff w) ν) z := by
    cases ν with
    | t => exact hc.J.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ E))
    | a =>
      exact ((hc.J.mul hc.σ).smul
        (contDiffAt_const (c := ContinuousLinearMap.id ℝ E))).add hc.M
    | y i => exact hc.J.smul (hc.D i)
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip
  have hp1 : ContDiffAt ℝ 1 (fun w => principal (b.coeff w) ν) z := hp.of_le (by simp)
  have hL := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1) (E := E →L[ℝ] E)
    (F := (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) L
  have hl : ContDiffAt ℝ 1 (fun w => L (principal (b.coeff w) ν)) z :=
    hL.contDiffAt.comp z hp1
  exact ContDiffAt.clm_comp (g := fun w => L (principal (b.coeff w) ν)) (f := S) hl hs

def fluxSlope (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E) (z : Q ι E) :=
  derivativeNorm (fluxMatrix b S .t) z + derivativeNorm (fluxMatrix b S .a) z +
    ∑ i, derivativeNorm (fluxMatrix b S (.y i)) z

theorem fluxSlope_nonneg (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (z : Q ι E) : 0 ≤ fluxSlope b S z :=
  add_nonneg (add_nonneg (derivativeNorm_nonneg _ _) (derivativeNorm_nonneg _ _))
    (Finset.sum_nonneg fun _ _ => derivativeNorm_nonneg _ _)

/-- B is the first derivative bound for the graph. The only coefficient
estimate is on the compact state set, before a chart or word is chosen. -/
structure DefectBound (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (K : Set (Q ι E)) (B CD : ℝ) : Prop where
  graph : 0 ≤ B
  nonneg : 0 ≤ CD
  metric : ∀ z ∈ K, ContDiffAt ℝ 1 S z
  cost : ∃ H : ℝ, ∀ z ∈ K, (∀ v, ‖v‖ ^ 2 ≤ H * S z v v) ∧ fluxSlope b S z * B * H ≤ CD

theorem defect_bound_of_compact (hk : IsCompact K) (hb : ∀ z ∈ K, b.RegularAt z)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z) (hf : ∀ z ∈ K, ∀ v, ‖v‖ ^ 2 ≤ H * S z v v)
    (hB : 0 ≤ B) : ∃ CD : ℝ, 0 ≤ CD ∧ DefectBound b S K B CD := by
  have hc (ν : Dir ι) : ContinuousOn (derivativeNorm (fluxMatrix b S ν)) K :=
    fun z hz => (derivativeNorm_continuous
      (fluxMatrix_smooth (hb z hz) (hs z hz) ν)).continuousWithinAt
  have hj : ContinuousOn (fluxSlope b S) K :=
    ((hc .t).add (hc .a)).add (continuousOn_finset_sum _ fun i _ => hc (.y i))
  obtain ⟨C,hC⟩ := hk.bddAbove_image ((hj.mul continuousOn_const).mul continuousOn_const :
    ContinuousOn (fun z => fluxSlope b S z * B * H) K)
  exact ⟨max 0 C, le_max_left _ _, hB, le_max_left _ _, hs, H, fun z hz =>
    ⟨hf z hz, (hC ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩⟩

theorem UniformTest.defect_bound (g : UniformTest b S K M H) (hk : IsCompact K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z) (hB : 0 ≤ B) :
    ∃ CD : ℝ, 0 ≤ CD ∧ DefectBound b S K B CD :=
  defect_bound_of_compact hk g.regular hs (fun z hz v => (g.form z hz v).reverse) hB

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

/-- The derivative in the flux is the state derivative evaluated at
the velocity of this very same graph along the coordinate line. -/
theorem fluxMatrix_line (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hs : ContDiffAt ℝ 1 S (q x)) (α : List κ) (ν : Dir ι) :
    deriv (matrixCurve (lines e t a y b q r α x) (lineSymm e t a y S q x) ν) 0 =
      fderiv ℝ (fluxMatrix b S ν) (q x) (directional e (direction t a y ν) q x) := by
  have hm := (fluxMatrix_smooth h.regular hs ν).differentiableAt le_rfl
  have hd := FromGraph.along e (direction t a y ν) ((contDiff_infty_iff_fderiv.mp h.graph).1 x)
  exact (hm.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (show q x = (q ∘ FromGraph.line x (e (direction t a y ν))) 0 by simp)).deriv

theorem fluxDefect_le (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hs : ContDiffAt ℝ 1 S (q x)) (hd : ∀ i, ‖directional e i q x‖ ≤ B)
    (α : List κ) (v : E) :
    |defect (lines e t a y b q r α x) (lineSymm e t a y S q x) v| ≤
      fluxSlope b S (q x) * B * ‖v‖ ^ 2 := by
  let F := matrixCurve (lines e t a y b q r α x) (lineSymm e t a y S q x)
  have one (ν : Dir ι) :
      |deriv (F ν) 0 v v| ≤ derivativeNorm (fluxMatrix b S ν) (q x) * B * ‖v‖ ^ 2 := by
    have hm : ‖deriv (F ν) 0‖ ≤ derivativeNorm (fluxMatrix b S ν) (q x) * B := by
      unfold F
      rw [fluxMatrix_line h hs]
      exact derivativeNorm_bound (fluxMatrix b S ν) (q x) (hd (direction t a y ν))
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact ((deriv (F ν) 0).le_opNorm₂ v v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (norm_nonneg _))
  unfold defect fluxSlope
  simp only [add_mul, Finset.sum_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (one .t) (one .a)))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => one (.y i))))

/-- This supplies the defect field of the upper budget, including for
arbitrary choices of the local part of the row errors. -/
theorem AtPoint.defect [DecidableEq κ] (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (g : DefectBound b S K B CD) (hk : q x ∈ K) (hd : ∀ i, ‖directional e i q x‖ ≤ B)
    (ψ : D → ℝ) (α : List κ) (ξ : ℝ) (L : Coupling.Pieces ι E) (v : E) :
    let j := h.jet ψ α ξ L
    |ColumnFlux.defect j.b j.S v| ≤ CD * j.A v v := by
  obtain ⟨H,hH⟩ := g.cost
  obtain ⟨hf,hc⟩ := hH _ hk
  have hp := mul_nonneg (fluxSlope_nonneg b S (q x)) g.graph
  refine (fluxDefect_le h (g.metric _ hk) hd α v).trans ?_
  refine (mul_le_mul_of_nonneg_left (hf v) hp).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (h.nonneg v)

end
end Cusp.StripNorm
