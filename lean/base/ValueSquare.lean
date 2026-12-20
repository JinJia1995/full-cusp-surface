import GeoChart
import NormRate
import GraphCompression

/-!
# Time derivative of the squared values on a graph

The squared norm of the right hand side retains the spacing.
Only a half power of the minimum spacing is lost. The estimate
uses the given smoothness of the norm square on the state space.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}


section Rate
variable {g : D → E × ℝ}

theorem pair_derivative (hg : ContDiff ℝ ∞ g)
    (hn : ContDiff ℝ 1 (fun v : E => ‖v‖^2))
    (e : κ → D) (t : κ) (x : D) {μ J : ℝ} (hm : 0 < μ) (hj : μ ≤ J) :
    |directional e t (fun u => ‖(g u).1‖^2 + (g u).2^2) x| ≤
      μ ^ (-(1:ℝ)/2) * ((‖(g x).1‖^2 + (g x).2^2) +
        2 * (J * ‖directional e t g x‖^2)) := by
  let p := FromGraph.line x (e t)
  let v := directional e t g x
  have h0 : p 0 = x := FromGraph.line_zero _ _
  have hp : HasDerivAt p (e t) 0 := FromGraph.line_deriv _ _
  have hd : HasDerivAt (g ∘ p) v 0 :=
    ((hg.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm)
  let f₁ := fun u => ‖(g u).1‖^2
  let f₂ := fun u => (g u).2^2
  have h₁ : DifferentiableAt ℝ f₁ x :=
    ((hn.comp (hg.fst.of_le (by simp))).differentiable le_rfl) x
  have h₂ : DifferentiableAt ℝ f₂ x := ((hg.snd.pow 2).differentiable (by simp)) x
  have d₁ : HasDerivAt (f₁ ∘ p) (directional e t f₁ x) 0 :=
    h₁.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have d₂ : HasDerivAt (fun s => ‖(g (p s)).2‖^2) (directional e t f₂ x) 0 := by
    simp only [Real.norm_eq_abs, sq_abs]
    exact h₂.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have ha := norm_rate_weighted hd.fst d₁ hm hj
  have hb := norm_rate_weighted hd.snd d₂ hm hj
  simp only [Function.comp_apply,h0, Real.norm_eq_abs, sq_abs] at ha hb
  have hc : directional e t (fun u => ‖(g u).1‖^2 + (g u).2^2) x =
      directional e t f₁ x + directional e t f₂ x :=
    DFunLike.congr_fun (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv (e t)
  rw [hc]
  refine ((abs_add_le _ _).trans (add_le_add ha hb)).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hm _).le
  have hJ := hm.le.trans hj
  have hp₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 2) hJ
  have hp₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v) 2) hJ
  rw [Real.norm_eq_abs, sq_abs] at hp₂
  change _ ≤ _ + 2 * (J * ‖v‖^2)
  linarith only [hp₁, hp₂]

end Rate

theorem AtPoint.value_square (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hp : ContDiff ℝ ∞ ψ) (hr : ValueRate.Equations e t b r ψ x)
    (hn : ContDiff ℝ 1 (fun v : E => ‖v‖^2))
    (α : List κ) (N : ℕ) {μ J : ℝ} (hm : 0 < μ) (hj : μ ≤ J) :
    |directional e t (chartValueSquare e q r φ ψ α) x| ≤
      μ ^ (-(1:ℝ)/2) * (density N α.length J (mixed e α (q-r) x) (mixed e α (φ-ψ) x) +
        2 * (J * ‖mixed e α ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) x‖^2)) := by
  let g := ValuePair.column e α q r φ ψ
  have hg : ContDiff ℝ ∞ g := Composition.smooth e α
    ((ValueRate.values_smooth h.graph h.position).sub (ValueRate.values_smooth h.ref hp))
  have he (u : D) : g u = ((mixed e α (q-r) u).1,mixed e α (φ-ψ) u) :=
    ValuePair.column_eq e α (h.graph.sub h.ref) (h.position.sub hp) u
  have hv : directional e t g x =
      mixed e α ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) x :=
    ValueRate.rate_eq α h.graph h.ref h.position hp (ValueRate.equations_of_evolution h.evolution) hr
  have hb := pair_derivative hg hn e t x hm hj
  rw [hv] at hb
  simp only [he] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl)
    (Real.rpow_pos_of_pos hm _).le)
  refine le_trans ?_ (base_le _ _ (hm.le.trans hj))
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonnegative _))

end
end Cusp.StripNorm
