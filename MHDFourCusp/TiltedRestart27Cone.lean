import MHDFourCusp.RegularTheorem
import FullCuspLocalBox

/-!
# Local comparison for different Cauchy data under one regular roof

A backward box of speed 7/4 still lies strictly under a roof of slope
at most 1/2 after a sufficiently small enlargement. Thus two actual
physical prefixes coincide wherever their traces agree throughout
the longitudinal interval cut out by the box.
-/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 6200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open FullBoundary
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {ε c : ℝ} {ξ η ζ : Space → State} {V W : Field}

/-- Passage from the physical causal speeds of the actual state ball
to the componentwise symmetric flux inequality uses its Rayleigh rays. -/
theorem Ball.speedBound (b : Ball c) (ε : ℝ) (ξ : Space → State) :
    SpeedBound (perturbedProblem ε ξ) metric (Metric.closedBall rest c) (7/4) := by
  intro j u hu z
  let P := perturbedProblem ε ξ
  by_cases hz : z = 0
  · simp [hz]
  have hz' : ray P metric u z ∈ P.B u :=
    subset_convexHull ℝ (ray P metric u '' {v | v ≠ 0}) ⟨z,hz,rfl⟩
  have speed := b.speed ε ξ u hu _ hz'
  have comp : ‖ray P metric u z (some j)‖ ≤ 7/4 :=
    (norm_le_pi_norm _ _).trans speed
  have val : ray P metric u z (some j) = fluxForm P metric j u z z / metric u z z := by
    simp [ray,Cartesian.e,Finset.sum_apply,Pi.single_apply]
  have sys : Branch.Symmetric P.A P.D metric P.Ω := symmetric_on domain_open (Subset.refl Ω)
  have pos := sys.positive u (b.safe u hu).1 z hz
  rw [val,Real.norm_eq_abs,abs_div,abs_of_pos pos,div_le_iff₀ pos] at comp
  exact comp

namespace Solenoidal

def span (z : Point) := |axis z| + 2*clock z + 1

theorem span_cont : Continuous span :=
  (axis.continuous.abs.add (continuous_const.mul clock.continuous)).add continuous_const

theorem roof_slope (hr : Roof ε T R) (x y : ℝ) : R x - R y ≤ |x-y|/2 := by
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hr.smooth_all.differentiable (by simp) x)
    (C := 1/2) (fun x _ => by rw [Real.norm_eq_abs]; exact hr.slope x)
    (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (by linarith only [h])

theorem prefix_compare (hr : Roof ε T R) (b : Ball c)
    (v : Prefix R 1 (datum ε η) V) (w : Prefix R 1 (datum ε ζ) W)
    (vs : ∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c)
    (ws : ∀ z, Closed R 1 z → W z ∈ Metric.closedBall rest c)
    (p : Point) (hp : p ∈ openRoof R)
    (trace : ∀ y : Space, |y 0| ≤ span p → η y = ζ y) :
    V p = W p := by
  have atZero (y : Point) (ht : clock y = 0) (hx : |axis y| ≤ span p) : V y = W y := by
    let x := Cartesian.spaceProj 2 y
    have eq : event 0 x = y := by rw [← ht]; exact GraphStep.event_of_point y
    calc
      V y = V (event 0 x) := congrArg V eq.symm
      _ = W (event 0 x) := by rw [v.initial,w.initial,datum,datum,trace x hx]
      _ = W y := congrArg W eq
  have h₀ : 0 ≤ clock p := hp.1
  rcases h₀.eq_or_lt with h|ht
  · exact atZero p h.symm (by unfold span; linarith only [h])
  have margin : 0 < R (axis p) - clock p := sub_pos.mpr hp.2
  let δ := min 1 (R (axis p) - clock p)
  have hd : 0 < δ := lt_min zero_lt_one margin
  have hd₁ : δ ≤ 1 := min_le_left _ _
  have hdm : δ ≤ R (axis p)-clock p := min_le_right _ _
  let π := FullAtlas.Overlap.π (n := 2)
  let l : Space := fun j => π j p-((7/4)*clock p+δ)
  let r : Space := fun j => π j p+((7/4)*clock p+δ)
  have inside (j : Fin 3) :
      l j+(7/4)*clock p < π j p ∧ π j p < r j-(7/4)*clock p := by
    dsimp only [l,r]
    constructor <;> linarith only [hd]
  refine FullRestart.slab_compare (Q := perturbedProblem ε η) (p := p) (U := V) (V := W)
    (symmetric_on domain_open (Subset.refl Ω)) (by norm_num) (b.speedBound ε η)
    ht inside ?_
  intro y hy
  have hy₁ : clock y ∈ Icc 0 (clock p) := hy.1
  have hy₂ := hy.2 0
  change axis p-((7/4)*clock p+δ)+(7/4)*clock y ≤ axis y ∧
    axis y ≤ axis p+((7/4)*clock p+δ)-(7/4)*clock y at hy₂
  have width : |axis p-axis y| ≤ (7/4)*(clock p-clock y)+δ := by
    rw [abs_le]
    constructor <;> linarith only [hy₂.1,hy₂.2]
  have hclosed : Closed R 1 y := by
    refine ⟨hy₁.1,?_⟩
    rw [one_mul]
    linarith only [roof_slope hr (axis p) (axis y),width,hdm,hy₁.2,hd]
  have vu := vs y hclosed
  have wu := ws y hclosed
  have hv := (b.safe _ vu).1
  have hw := (b.safe _ wu).1
  refine ⟨vu,hv,hw,v.smooth.contDiffAt.of_le (by simp),w.smooth.contDiffAt.of_le (by simp),
    (equations_iff hv (fderiv ℝ V y Divergence.dt) (Divergence.spatial V y)).mpr
      (Divergence.physical_at (v.solves y hclosed).self_of_nhds),
    (equations_iff hw (fderiv ℝ W y Divergence.dt) (Divergence.spatial W y)).mpr
      (Divergence.physical_at (w.solves y hclosed).self_of_nhds),?_⟩
  intro hy
  apply atZero _ hy
  have tri := abs_sub_le (axis y) (axis p) 0
  rw [sub_zero,sub_zero,abs_sub_comm (axis y) (axis p)] at tri
  unfold span
  linarith only [tri,width,hy₁.1,ht,hd₁]

end Solenoidal
end MHDFourCusp.MHD.CartesianEnergy
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Ball.speedBound
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.prefix_compare
