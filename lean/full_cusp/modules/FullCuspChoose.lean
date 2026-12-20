import FullCuspComplete
import FullCuspSolution

/-!
# The order of choices in the physical problem

The cone speed and the derivative bound are fixed first. The smallness
threshold for the physical datum is then independent of the transverse
point, the slope, and the members of the approximating sequence.
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullCurrent FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology ContDiff
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

open FullAtlas FullLeaves Branch

def FrameData.errorFactor (b : FrameData g N center radius τ) (K : ℝ) :=
  584*(b.C*g.ref.c + K*b.width (g.ref.c/2))

def tilt (w : ℝ → ℝ) (x₀ δ : ℝ) := 2*Plane.T w x₀*(8*δ)

/-- Quantitative output of the choices, before the physical charts
are identified on intersections. -/
structure Selection (b : FrameData g N center radius τ) (J : Init E)
    (K ν : ℝ) where
  δ : ℝ
  positive : 0 < δ
  α : ℝ
  β : ℝ
  sync : SyncSize g τ α β
  angular : δ ≤ β
  shallow : tilt w x₀ δ * ν < 1
  budget : Budget τ (Plane.T w x₀) (g.win.m/2/2) K (g.ref.c/2)
    (b.width (g.ref.c/2)) (b.errorFactor K) δ (size N center radius J)
  c : ∀ i : Parameter δ, Cut b J i
  m : ∀ i, (c i).graph.Graph
  small : ∀ i : Parameter δ, b.ξ J i ≤ min τ 1
  entrance : ∀ i : Parameter δ, b.ξ J i ≤ α

theorem slope_size {β ν : ℝ} (hβ : 0 < β) (w : ℝ → ℝ) (x₀ : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ β ∧ ∀ δ : ℝ, 0 < δ → δ ≤ γ → tilt w x₀ δ * ν < 1 := by
  have hc : Continuous (fun d => tilt w x₀ d * ν) := by unfold tilt; fun_prop
  obtain ⟨r,hr,small⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hc.tendsto 0).eventually (gt_mem_nhds (show tilt w x₀ 0 * ν < 1 by simp [tilt])))
  refine ⟨min r β,lt_min hr hβ,min_le_right _ _,?_⟩
  intro δ hd he
  apply small
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_pos hd]
  exact he.trans (min_le_left _ _)

variable [FiniteDimensional ℝ E]

theorem FrameData.select (b : FrameData g N center radius τ) (prod : Produces b)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) {K : ℝ} (hK : 0 < K) (ν : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ J : Init E, WeakPerturbation N per center radius J →
      size N center radius J ≤ ε₀ → Nonempty (Selection b J K ν) := by
  obtain ⟨α,β,hα,hβ,hsync⟩ := g.sync_size hτ
  obtain ⟨γ,hγ,limit,shallow⟩ := slope_size (ν := ν) hβ w x₀
  obtain ⟨δ₀,e,hδ,_,step,he,choose⟩ := b.choose prod (lt_min hα (lt_min hτ one_pos)) hγ
  obtain ⟨δ,r,hd,ha,hr,valid⟩ := choose_budget (k := g.win.m/2/2)
    hτ (hτ.trans hT) hK (half_pos g.ref.positive) hδ (b.width (g.ref.c/2)) (b.errorFactor K)
  refine ⟨min e r, lt_min he hr, ?_⟩
  intro J data small
  obtain ⟨c,hc⟩ := choose δ hd ha J data (small.trans (min_le_left _ _))
  exact ⟨⟨δ,hd,α,β,hsync,ha.trans (step.trans limit),shallow δ hd (ha.trans step),
    valid _ (Real.sqrt_nonneg _) (small.trans (min_le_right _ _)),c,
    fun i => Classical.choice (hc i).2,fun i => (hc i).1.trans (min_le_right _ _),
    fun i => (hc i).1.trans (min_le_left _ _)⟩⟩

/-- A uniform comparison cone also bounds the energy flux on every
overlap. Here it is convenient to take the larger of the two speeds. -/
theorem FrameData.speeds (b : FrameData g N center radius τ)
    (sys : Symmetric A D B Ω) :
    ∃ μ ν : ℝ, 0 < μ ∧ 1 ≤ ν ∧ Overlap.Compares A D b.K μ ∧
      SpeedBound (problem A D Ω 0) B b.K ν :=
  let ⟨μ,hμ,agree⟩ := Overlap.comparison sys b.compact b.inside
  let ⟨ν,hν,speed⟩ := fixed_speed (Q := problem A D Ω 0) sys b.compact b.inside
  ⟨μ,ν,hμ,hν,agree,speed⟩

variable {K μ ν : ℝ}

omit [FiniteDimensional ℝ E] in
theorem Selection.slope (s : Selection b J K (max μ ν)) (hT : 0 < Plane.T w x₀) :
    tilt w x₀ s.δ * μ < 1 ∧ tilt w x₀ s.δ * ν < 1 := by
  have hd := s.positive
  have h : 0 ≤ tilt w x₀ s.δ := by unfold tilt; positivity
  exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) h).trans_lt s.shallow,
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h).trans_lt s.shallow⟩

omit [FiniteDimensional ℝ E] in
theorem clock_smooth {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
    {k : Cuts (Parameter δ) 2 E} (M : Matches b c m k.toSeparate) (i : Parameter δ) :
    ContDiff ℝ ∞ (k.H i) := by
  rw [M.top]
  exact (contDiff_const.mul (contDiff_const.add i.smooth))

end
end Cusp.FullClock

#print axioms Cusp.FullClock.FrameData.select
