import FullCuspLocalCompare
import FullCuspOutside
import FullCuspInverse

/-!
# Extending through a regular point of the first-contact graph

The inverse graph of one cut supplies a smooth representative for
the initial values on a small ball in the central region. For the
exterior we use the regular comparison sequence at a single time
chosen before the perturbation.
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}
open FullAtlas FullRestart Branch
open scoped ContDiff

variable {K ν C : ℝ} {W : Set E}


def BallStart (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E) (Ω : Set E) : Prop :=
  ∀ (V : Space 2 → E) (p : Space 2), ContDiffAt ℝ 10 V p → V p ∈ Ω →
    ∃ r > (0:ℝ), ∀ s ∈ Ioo (time 2 p - r) (time 2 p), ∃ v : Space 2 → E,
      ∀ q ∈ Metric.ball p r, v q ∈ Ω ∧ ContDiffAt ℝ 1 v q ∧ equation A D v q ∧
        (time 2 q = s → v q = V q)

theorem step_size {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hn : 1 ≤ ν) :
    ∃ d : ℝ, 0 < d ∧ d < t ∧ 10*ν*d < r := by
  have hv := zero_lt_one.trans_le hn
  let d := min (t/2) (r/(20*ν))
  have hp : 0 < d := lt_min (by positivity) (by positivity)
  have hs := (le_div_iff₀ (show 0 < 20*ν by positivity)).mp (show d ≤ r/(20*ν) from min_le_right _ _)
  exact ⟨d,hp,(min_le_left _ _).trans_lt (half_lt_self ht),by linarith⟩

variable [FiniteDimensional ℝ E]

theorem at_regular_point (sys : Symmetric A D B Ω) (solve : BallStart A D Ω)
    {U V : Space 2 → E} {R H : Y 2 → ℝ} {p : Space 2} {L : ℝ}
    (safe : W ⊆ Ω) (hn : 1 ≤ ν) (speed : SpeedBound (problem A D Ω 0) B W ν)
    (hL : 0 ≤ L) (small : L*(8*ν) < 1)
    (slope : ∀ y z, R y - R z ≤ L * dist y z)
    (slope' : ∀ y z, H y - H z ≤ L * dist y z)
    (sol : Overlap.Classical A D W R U) (ht : 0 < time 2 p)
    (touch : time 2 p = H (transverse p))
    (reg : ContDiffAt ℝ 10 V p) (inside : V p ∈ Ω)
    (value : ∀ᶠ q in 𝓝 p, q ∈ below H → V q = U q) :
    Overshoot (problem A D Ω U) R U p := by
  obtain ⟨r,hr,new⟩ := solve V p reg inside
  obtain ⟨r',hr',eq⟩ := Metric.eventually_nhds_iff.mp value
  obtain ⟨d,hd,dt,step⟩ := step_size (lt_min hr hr') ht hn
  have hv := zero_lt_one.trans_le hn
  have lo : L * ν < 1 := by linarith
  have v₁ := mul_le_mul_of_nonneg_right hn hd.le
  let s := time 2 p-d
  have live : s ∈ Ioo (time 2 p-r) (time 2 p) :=
    ⟨by unfold s; linarith [(lt_min_iff.mp step).1],sub_lt_self _ hd⟩
  obtain ⟨v,law⟩ := new s live
  apply match_ball (Q := problem A D Ω U) (V := v) sys safe hn speed hL lo slope sol
    (show time 2 p = s+d by simp [s]) hd (sub_pos.mpr dt)
  intro q hq
  have dist := Metric.mem_ball.mp hq
  have bounds := lt_min_iff.mp step
  obtain ⟨good,cd,pde,trace⟩ := law q (Metric.mem_ball.mpr (by linarith [bounds.1]))
  refine ⟨good,cd,pde,?_⟩
  intro timeq _
  refine (trace timeq).trans (eq (by linarith [bounds.2]) ⟨by rw [timeq];exact (sub_pos.mpr dt).le,?_⟩)
  have through := (slope' (transverse p) (transverse q)).trans
    (mul_le_mul_of_nonneg_left (latitude p q) hL)
  rw [dist_comm] at through
  rw [timeq]
  unfold s
  linarith only [touch,through,mul_le_mul_of_nonneg_left dist.le hL,
    mul_lt_mul_of_pos_right small hd,hd]

theorem Foliation.inner (s : Foliation b J K (8*ν) C)
    (sys : Symmetric A D B Ω) (solve : BallStart A D Ω)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol)
    (hn : 1 ≤ ν) (speed : SpeedBound (problem A D Ω 0) B b.K ν)
    (x : ℝ) (y : Y 2) (near : |x-g.ref.track (Plane.T w x₀) 0| ≤ 9*b.d/4)
    (reg : x ≠ (chart s.covered).location y) :
    Overshoot (problem A D Ω (field s.covered)) (T s.covered) (field s.covered)
      (event (T s.covered y) x y) := by
  obtain ⟨V,regV,inside,value⟩ := s.matchData.inverse_patch hτ hT s.narrow tight s.small
    s.covered x y near reg
  have sol := glued_solution s.matchData s.positive s.fields s.covered
  exact at_regular_point sys solve b.inside hn speed s.fields.nonneg s.shallow
    (Assembly.slope s.covered s.fields) (s.fields.slope (pick s.covered y))
    sol.classical (by rw [time_event];exact sol.positive y)
    (by rw [time_event,transverse_event];rfl) regV inside value


theorem Foliation.outer (s : Foliation b J K (8*ν) C)
    (sys : Symmetric A D B Ω) (_hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (hn : 1 ≤ ν) (speed : SpeedBound (problem A D Ω 0) B b.K ν)
    {r : ℝ} {H : Set E} (inside : H ⊆ Ω) (outer : ExteriorStep b r H)
    {d : ℝ} (hd : 0 < d) (step : d < τ) (limit : 10*ν*d < min r (b.d/4))
    (prev : Plane.T w x₀ - d < (s.c (flat s.positive)).S)
    (x : ℝ) (y : Y 2) (near : |T s.covered y - Plane.T w x₀| ≤ d/4)
    (far : 9*b.d/4 < |x-g.ref.track (Plane.T w x₀) 0|) :
    Overshoot (problem A D Ω (field s.covered)) (T s.covered) (field s.covered)
      (event (T s.covered y) x y) := by
  let t := Plane.T w x₀ - d
  let p := event (T s.covered y) x y
  let a := T s.covered y - t
  have hv := zero_lt_one.trans_le hn
  have ht : 0 < t := sub_pos.mpr (step.trans hT)
  have h₁ : 0 < a := by unfold a t;linarith [(abs_le.mp near).1]
  have h₂ : a ≤ 2*d := by unfold a t;linarith [(abs_le.mp near).2]
  have timep : time 2 p = t+a := by unfold p a;rw [time_event];ring
  have h₃ : 4*ν*a ≤ 8*ν*d := by linarith [mul_le_mul_of_nonneg_left h₂ hv.le]
  have h₄ : d ≤ ν*d := le_mul_of_one_le_left hd.le hn
  have h₅ := lt_min_iff.mp limit
  have small : tilt w x₀ s.δ * ν < 1 := by linarith only [s.shallow]
  obtain ⟨V,_,solution,trace⟩ := outer s t ⟨by unfold t;linarith,prev⟩
  apply match_ball (Q := problem A D Ω (field s.covered)) (V := V) sys b.inside hn speed
    s.fields.nonneg small (Assembly.slope s.covered s.fields)
    (glued_solution s.matchData s.positive s.fields s.covered).classical timep h₁ ht
  intro q live
  have src := Metric.mem_ball.mp live
  have timeq := abs_lt.mp ((time_dist q p).trans_lt src)
  have int : time 2 q ∈ Ioo (t-r) (t+r) :=
    ⟨by linarith [h₅.1,timeq.1],by linarith [h₅.1,timeq.2]⟩
  obtain ⟨range,cd,law⟩ := solution q int
  refine ⟨inside range,cd,law,fun e _ => trace q e ?_⟩
  have proj : |longitudinal 2 q - longitudinal 2 p| ≤ dist q p := by
    rw [← Real.dist_eq];exact dist_le_pi_dist q p (some 0)
  have center : g.ref.track (Plane.T w x₀) 0 = x₀+Plane.T w x₀*w x₀ := by
    simp only [Reference.track,Function.comp_apply,g.ref.center]
  rw [center] at far
  have long : longitudinal 2 p = x := long_event _ _ _
  rw [long] at proj
  by_contra! bad
  have tri := abs_sub_le x (longitudinal 2 q) (x₀+Plane.T w x₀*w x₀)
  rw [abs_sub_comm x (longitudinal 2 q)] at tri
  linarith [h₅.2]

end
end Cusp.FullClock
