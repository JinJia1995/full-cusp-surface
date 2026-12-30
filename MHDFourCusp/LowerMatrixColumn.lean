import MHDFourCusp.LowerMatrixThreshold
import MHDFourCusp.PressureDensity

/-!
# The actual longitudinal column in a pressure chart

The estimate holds for all words. At the top order a different
transverse column occurs, but its square is still nonnegative.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


variable {K : Set Q} {M H G c j₀ T μ : ℝ}

def cost (M L j₀ T : ℝ) := rate L j₀ T * StripNorm.columnCost M

theorem cost_nonneg (hM : 1 ≤ M) (hl : 1 ≤ L) (hj : 0 < j₀) (ht : 0 ≤ T) :
    0 ≤ cost M L j₀ T :=
  mul_nonneg (rate_nonneg (zero_le_one.trans hl) hj ht)
    (zero_le_one.trans (StripNorm.columnCost_one hM))

theorem raw_Z (h : Smooth q x) (hu : q.J x ≤ 1)
    (g : StripNorm.UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
    (N : ℕ) (α : Word) :
    q.J x * ‖Top.Z q α x‖^2 ≤ StripNorm.columnCost M * Hierarchy.raw q N α x := by
  obtain ⟨δ,hδ,hh⟩ := g.estimates
  obtain ⟨ha,hb⟩ := hh _ hk h.valid.positive.le hu
  let w := jet α (state q) x
  have hc := StripNorm.column_compare N α.length w (jet α q.Φ x)
    ha hδ hb h.valid.positive hu h.valid.base.normalized h.valid.base.residual
    (h.gauge_V α) (h.gauge_W α)
  refine le_trans ?_ hc.forward
  unfold StripNorm.columnDensity
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) h.valid.positive.le).trans
    (le_add_of_nonneg_left (StripNorm.base_nonneg _ _))
  split <;> exact Equivalence.sq_nonnegative _

theorem estimate_of_column (h : Smooth q x) (hu : q.J x ≤ 1) (hs : Separation q.e K G)
    (hk : state q x ∈ K) (hH : 1 ≤ H) (hA : ∀ v, ‖v‖^2 ≤ H * Top.A q x v v)
    (hb : CoefficientBounds (graph q cut ν).fields x L)
    (hc : 0 < c) (hp : 0 < μ) (hi : μ ≤ q.J x)
    (hm : |(graph q cut ν).fields.m x| ≤ 1)
    (hn : 0 ≤ (graph q cut ν).fields.m' x)
    (ht : Threshold G L H c j₀ T ((graph q cut ν).fields.m x)
      ((graph q cut ν).fields.m' x) (q.J x))
    (N : ℕ) (α : Word)
    (hz : q.J x * ‖Top.Z q α x‖^2 ≤ StripNorm.columnCost M * Hierarchy.raw q N α x) :
    |defect (graph q cut ν).fields x (Top.Z q α x)| ≤
      1/4 * (graph q cut ν).damping (field q α) c x +
        cost M L j₀ T * μ ^ (-(1:ℝ)/2) * Hierarchy.raw q N α x := by
  let f := (graph q cut ν).fields
  let z := Top.Z q α x
  let u := (Top.c q x).M z
  have h₁ : ‖u‖^2 ≤ H * f.A x u u := hA u
  have h₂ : ‖z‖^2 ≤ H * f.A x z z := hA z
  have hw : |partialD .a f.B x z z| ≤ L * ‖z‖^2 := by
    rw [sq,← mul_assoc]
    exact StripNorm.lower_form_abs hb.Ba le_rfl le_rfl
  have hy : |f.remainder x z z| ≤ remainderCost L (f.m x) (f.m' x) (q.J x) * ‖z‖^2 := by
    rw [sq,← mul_assoc]
    exact StripNorm.lower_form_abs (remainder h hb hm) le_rfl le_rfl
  have hl := zero_le_one.trans hb.large
  have hw' : |partialD .a f.B x z z| ≤ G * L * ‖u‖ * ‖z‖ := quadratic h hs hk hb z
  have h₃ := absorb ht hp hi hu hl hc (zero_lt_one.trans_le hH) hn h₁ h₂ hw' hw hy
  dsimp only [f,z] at h₃
  unfold defect
  refine h₃.trans (add_le_add ?_ ?_)
  · have he : 0 ≤ (graph q cut ν).squareY (field q α) x := h.frame.nonnegY _
    unfold Graph.damping
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) hc.le)) (by norm_num)
  · have hr := rate_nonneg hl ht.floor ht.nonneg
    have hw := Real.rpow_pos_of_pos hp (-(1:ℝ)/2)
    refine (mul_le_mul_of_nonneg_left hz (mul_nonneg hr hw.le)).trans_eq ?_
    unfold cost
    ring

theorem estimate (h : Smooth q x) (hu : q.J x ≤ 1) (hs : Separation q.e K G)
    (g : StripNorm.UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
    (hb : CoefficientBounds (graph q cut ν).fields x L)
    (hc : 0 < c) (hp : 0 < μ) (hi : μ ≤ q.J x)
    (hm : |(graph q cut ν).fields.m x| ≤ 1)
    (hn : 0 ≤ (graph q cut ν).fields.m' x)
    (ht : Threshold G L H c j₀ T ((graph q cut ν).fields.m x)
      ((graph q cut ν).fields.m' x) (q.J x))
    (N : ℕ) (α : Word) :
    |defect (graph q cut ν).fields x (Top.Z q α x)| ≤
      1/4 * (graph q cut ν).damping (field q α) c x +
        cost M L j₀ T * μ ^ (-(1:ℝ)/2) * Hierarchy.raw q N α x := by
  exact estimate_of_column h hu hs hk g.metric (fun v => (g.form _ hk v).reverse)
    hb hc hp hi hm hn ht N α (raw_Z h hu g hk N α)

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
