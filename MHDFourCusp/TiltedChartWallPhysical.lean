import MHDFourCusp.TiltedChartWallMargin
import MHDFourCusp.TiltedChartPressureWindow
import MHDFourCusp.LocalPressure
import MHDFourCusp.PressureLeibniz

/-!
# The two fixed walls in Cartesian variables

The chart need only agree as a germ with the physical solution at
its old roots. Only actual Cartesian first and second derivatives on
the outer bands are charged, never derivatives of an extended chart.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Set Filter Topology
open PressureRows (Chart Axis Slopes HasD D db dy label jetAt pressureX pressureY)
open PressureRows.Chart (restartRayAt)
open Divergence (Point Field)
open scoped ContDiff

variable {q : Chart} {z : Point} {u : Field} {ℓ : Row} {base : State}
    {ε W κ A B a b c l r : ℝ}

def value (u : Field) (ℓ : Row) (z : Point) (x : ℝ) := ℓ (u (restartRayAt z x))
def normal (u : Field) (ℓ : Row) (z : Point) (x : ℝ) :=
  pressureX ℓ (jetAt u (restartRayAt z x))
def transverse (u : Field) (ℓ : Row) (z : Point) (x : ℝ) :=
  pressureY ℓ (jetAt u (restartRayAt z x))

theorem ray_deriv (z : Point) (a : ℝ) : HasDerivAt (restartRayAt z) db a := by
  simpa only [one_smul,restartRayAt] using
    (((hasDerivAt_id' a).sub_const (label z)).smul_const db).const_add z

theorem graph_ray (q : Chart) (z : Point) (a : ℝ) :
    q.graph (restartRayAt z a) = restartRayAt z (q.Φ (restartRayAt z a)) := by
  have ha : label (restartRayAt z a) = a := by
    rw [restartRayAt,map_add,map_smul,PressureRows.label_b,smul_eq_mul,mul_one,add_sub_cancel]
  rw [Chart.graph,ha]
  unfold restartRayAt
  rw [add_assoc,← add_smul]
  congr 2
  ring

theorem value_deriv {x : ℝ} (h : DifferentiableAt ℝ u (restartRayAt z x)) :
    HasDerivAt (value u ℓ z) (normal u ℓ z x) x :=
  (ℓ.hasFDerivAt.comp _ h.hasFDerivAt).comp_hasDerivAt x (ray_deriv z x)

/-- Distinguish the true Cartesian field from the local chart representative. -/
structure OldRoot (q : Chart) (u : Field) (z : Point) (base : State) (κ c v : ℝ) : Prop where
  valid : q.Valid (restartRayAt z v)
  agree : q.u =ᶠ[𝓝 (q.graph (restartRayAt z v))] u
  level : q.e.ℓ (q.U (restartRayAt z v)) = v+c
  cap : q.J (restartRayAt z v) ≤ 1
  state : dist (q.U (restartRayAt z v)) base ≤ κ
  slope : ‖fun j => q.K j (restartRayAt z v)‖ ≤ κ

theorem OldRoot.on_chart {v : ℝ} (h : OldRoot q u z base κ c v) (hκ : 0 ≤ κ) :
    let X := q.Φ (restartRayAt z v)
    HasDerivAt (q.Φ ∘ restartRayAt z) (q.J (restartRayAt z v)) v ∧
      0 < q.J (restartRayAt z v) ∧ value u q.e.ℓ z X = v+c ∧
      HasDerivAt (value u q.e.ℓ z) (normal u q.e.ℓ z X) X ∧
      Pencil (u ∘ restartRayAt z) (normal u q.e.ℓ z)
        (transverse u q.e.ℓ z) base 1 κ X := by
  let t := restartRayAt z v
  let X := q.Φ t
  have hv : q.Valid t := h.valid
  have field : q.u =ᶠ[𝓝 (q.graph t)] u := h.agree
  have hg : q.graph t = restartRayAt z X := graph_ray q z v
  have diff := hv.solution.differentiableAt (by decide)
  have graph := hv.graph.differentiableAt (by decide)
  have df : DifferentiableAt ℝ u (restartRayAt z X) := by
    rw [← hg]
    exact field.differentiableAt_iff.mp diff
  have hu : u (restartRayAt z X) = q.U t := by
    rw [← hg,← field.self_of_nhds]; rfl
  have hjet : jetAt u (restartRayAt z X) = jetAt q.u (q.graph t) := by
    rw [← hg,jetAt,jetAt,field.self_of_nhds,field.fderiv_eq]
  have hn : q.J t * normal u q.e.ℓ z X = 1 := by
    have hb := (hv.gauge db).self_of_nhds
    rw [PressureRows.label_b,Chart.U_D graph diff,PressureRows.label_b,sub_smul,
      one_smul,← add_sub_assoc,add_sub_cancel_left,map_smul,smul_eq_mul] at hb
    rw [normal,hjet]
    exact hb
  have hp : 1 ≤ normal u q.e.ℓ z X := by
    apply le_of_mul_le_mul_left _ hv.positive
    rw [mul_one,hn]
    exact h.cap
  have hpos := zero_le_one.trans hp
  refine ⟨graph.hasFDerivAt.comp_hasDerivAt v (ray_deriv z v),hv.positive,?_,
    value_deriv df,hp,?_,?_⟩
  · change q.e.ℓ (u (restartRayAt z X)) = _
    rw [hu]
    exact h.level
  · change dist (u (restartRayAt z X)) base ≤ _
    rw [hu]
    exact h.state
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hκ hpos)]
    intro j
    have hy : transverse u q.e.ℓ z X j = -(q.K j t * normal u q.e.ℓ z X) := by
      have hh := (hv.gauge (dy j)).self_of_nhds
      rw [Chart.U_D graph diff,PressureRows.label_y,sub_zero,map_add,map_smul,smul_eq_mul] at hh
      rw [transverse,normal,hjet]
      exact eq_neg_of_add_eq_zero_left hh
    rw [hy,norm_neg,Real.norm_eq_abs,abs_mul,abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right
      ((by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j => q.K j t) j :
        |q.K j t| ≤ ‖fun j => q.K j t‖).trans h.slope) hpos

/-- A Cartesian normal word and the three second-order words used in
the wall argument. The two word lengths have the distinct costs supplied
by spatial rescaling. -/
structure SideJets (u : Field) (A ε : ℝ) (p : Point) : Prop where
  smooth : ContDiffAt ℝ 2 u p
  first : ‖D db u p‖ ≤ A / ε^8
  xx : ‖D db (D db u) p‖ ≤ A / ε^16
  xy : ∀ j, ‖D db (D (dy j) u) p‖ ≤ A / ε^16

theorem SideJets.of_words {p : Point} (smooth : ContDiffAt ℝ 2 u p)
    (words : ∀ β : PressureWord.Word, 0 < β.length → β.length ≤ 2 →
      ‖PressureWord.jet β u p‖ ≤ A / ε^(8*β.length)) :
    SideJets u A ε p := by
  exact ⟨smooth,words [some 0] (by decide) (by decide),
    words [some 0,some 0] (by decide) (by decide),
    fun j => words [some j.succ,some 0] (by simp) (by simp)⟩

theorem row_norm (i : Family) (he : 0 < ε) :
    ‖Pressure.row (ε * Pressure.slope i)‖ = ‖Pressure.row (Pressure.slope i)‖ / ε := by
  have scale : Pressure.row (ε * Pressure.slope i) = ε⁻¹ • Pressure.row (Pressure.slope i) := by
    rw [Pressure.row,Pressure.row,mul_inv_rev,smul_smul,mul_comm]
  rw [scale]
  refine (norm_smul (ε⁻¹) (Pressure.row (Pressure.slope i))).trans ?_
  rw [norm_inv,Real.norm_eq_abs,abs_of_pos he,div_eq_inv_mul]

theorem SideJets.band {x : ℝ} (h : SideJets u A ε (restartRayAt z x))
    (he : 0 < ε) (he₁ : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (row : ‖ℓ‖ ≤ B / ε) :
    Band (value u ℓ z) (normal u ℓ z) (u ∘ restartRayAt z)
      (transverse u ℓ z) ((1+B)*A / ε^17) x := by
  have h₂ (v : State) (hv : ‖v‖ ≤ A / ε^16) : ‖ℓ v‖ ≤ (1+B)*A / ε^17 := by
    refine (ℓ.le_opNorm v).trans ((mul_le_mul row hv (norm_nonneg _) (by positivity)).trans ?_)
    rw [div_mul_div_comm,← pow_succ']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hA) (by positivity)
  have diff := h.smooth.differentiableAt (by decide)
  have line (v : Point) : HasDerivAt (fun s => ℓ (D v u (restartRayAt z s)))
      (ℓ (D db (D v u) (restartRayAt z x))) x :=
    (ℓ.hasFDerivAt.comp _ (HasD.mixed h.smooth db v).diff.hasFDerivAt).comp_hasDerivAt
      x (ray_deriv z x)
  refine ⟨value_deriv diff,⟨_,line db,h₂ _ h.xx⟩,?_,?_⟩
  · refine ⟨fun j => ℓ (D db (D (dy j) u) (restartRayAt z x)),
      hasDerivAt_pi.mpr (fun j => line (dy j)),?_⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => h₂ _ (h.xy j)
  · refine ⟨_,diff.hasFDerivAt.comp_hasDerivAt x (ray_deriv z x),h.first.trans ?_⟩
    exact div_le_div₀ (by positivity) (by nlinarith only [mul_nonneg hA hB])
      (by positivity) (pow_le_pow_of_le_one he.le he₁ (by decide))

/-- The full bracket in physical space. The label offset c is retained;
the spectral radius can be chosen strictly smaller than the available one. -/
theorem of_physical
    (he : 0 < ε) (he₁ : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ : 0 < κ)
    (row : ‖q.e.ℓ‖ ≤ B / ε) (hw : ε^20 ≤ W)
    (small : 2*((1+B)*A)*ε^3 ≤ min (1/4) (κ/8))
    (ab : a < b) (left : |q.Φ (restartRayAt z a)-l| ≤ ε^20/2)
    (right : |q.Φ (restartRayAt z b)-r| ≤ ε^20/2)
    (roots : ∀ v ∈ Icc a b, OldRoot q u z base (κ/2) c v)
    (sides : ∀ x, |x-l| ≤ W ∨ |x-r| ≤ W → SideJets u A ε (restartRayAt z x)) :
    Margin (value u q.e.ℓ z) (normal u q.e.ℓ z)
      (l-ε^20) (r+ε^20) (a+c) (b+c) (1/2) (ε^20/4) ∧
    (∀ x ∈ Icc (l-ε^20) (r+ε^20), Pencil (u ∘ restartRayAt z)
      (normal u q.e.ℓ z) (transverse u q.e.ℓ z) base (1/2) κ x) ∧
    (∀ v ∈ Icc a b, q.Φ (restartRayAt z v) ∈ Ioo (l-ε^20) (r+ε^20)) :=
  of_graph (Φ := q.Φ ∘ restartRayAt z) (J := q.J ∘ restartRayAt z)
    he (by positivity) hκ hw small ab left right
    (fun v hv => (roots v hv).on_chart (half_pos hκ).le)
    (fun x hx => (sides x hx).band he he₁ hA hB row)

end MHDFourCusp.MHD.GraphVector.FixedWall
end

#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.OldRoot.on_chart
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.SideJets.of_words
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.row_norm
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.of_physical
