import FullCuspOvershoot
import FullCuspExteriorRestart
import FullCuspLocalStart
import FullCuspDetailed

/-!
# Classical continuation at every other point on the graph of T

Only a slightly larger compact state set is needed for the local
extensions. The interval for the exterior solution is fixed first.
We then reduce the original data threshold so that every top is
reachable from one earlier slice of that solution.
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

variable [FiniteDimensional ℝ E]

theorem ball_solver (sys : Symmetric A D B Ω) : BallStart A D Ω := by
  intro V p reg mem
  exact local_start sys reg mem

theorem FrameData.restart (b : FrameData g N center radius τ)
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol)
    (hn : 1 ≤ ν) (speed : SpeedBound (problem A D Ω 0) B b.K ν) :
    ∃ ε₀ > (0:ℝ), ∀ {J : Init E} {K C : ℝ} (s : Foliation b J K (8*ν) C),
      WeakPerturbation N per center radius J → size N center radius J ≤ ε₀ →
      ∀ x y, x ≠ (chart s.covered).location y →
      Overshoot (problem A D Ω (field s.covered)) (T s.covered)
        (field s.covered) (event (T s.covered y) x y) := by
  obtain ⟨r,hr,H,_,safe,outer⟩ := b.exterior_restart sys prof
  obtain ⟨d,hd,step,limit⟩ := step_size (lt_min hr (div_pos b.depth (by norm_num : (0:ℝ)<4))) hτ hn
  obtain ⟨L,hL,bound⟩ := b.contact_bound hτ hT tight
  refine ⟨d/4/L,by positivity,?_⟩
  intro J K C s data small x y regular
  have close (y) : |T s.covered y - Plane.T w x₀| ≤ d/4 := by
    have le := (le_div_iff₀' hL).mp small
    have cmp := bound s.positive s.matchData s.narrow s.small data s.covered y
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans cmp)).trans le
  obtain ⟨z,hz⟩ :=
    (flat_minimum s.matchData s.positive hτ hT s.narrow tight s.small s.covered).1
  have prev : Plane.T w x₀ - d < (s.c (flat s.positive)).S := by
    rw [← hz];linarith [(abs_le.mp (close z)).1]
  rcases le_or_gt |x-g.ref.track (Plane.T w x₀) 0| (9*b.d/4) with h|h
  · exact s.inner sys (ball_solver sys) hτ hT tight hn speed x y h regular
  · exact s.outer sys hτ hT hn speed safe outer hd step limit prev x y (close y) h

omit [FiniteDimensional ℝ E] in
theorem speed_enlarge (sys : Symmetric A D B Ω)
    {H : Set E} (safe : H ⊆ Ω) (inc : H ⊆ W) (hn : 1 ≤ ν)
    (speed : SpeedBound (problem A D Ω 0) B W ν) :
    SpeedBound (problem A D Ω 0) B H (8*ν) := by
  intro j v hv z
  have nn : 0 ≤ B v z z := by
    by_cases h : z = 0
    · simp [h]
    · exact (sys.positive v (safe hv) z h).le
  exact (speed j v (inc hv) z).trans (mul_le_mul_of_nonneg_right (by linarith) nn)

end
end Cusp.FullClock

#print axioms Cusp.FullClock.ball_solver
#print axioms Cusp.FullClock.FrameData.restart
