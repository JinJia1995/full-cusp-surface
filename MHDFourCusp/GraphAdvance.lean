import MHDFourCusp.GraphFront
import MHDFourCusp.RestartBounds

/-!
# A uniform gain in height

The amplitude is fixed before the lower bound m on spacing is chosen.
The step may depend on both numbers. Its independence of the previous
development and of the interpolation parameter makes continuation possible.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open MHD PlaneRays PlaneFlow Set Filter Topology
open scoped ContDiff

def horizon := 2 * Family.leftFast.τ + 1

theorem horizon_pos : 0 < horizon := by
  have := Family.leftFast.τ_pos
  unfold horizon
  positivity

structure Control (ε : ℝ) (K : Set State) (C : ℝ) : Prop where
  pos : 0 < ε
  compact : IsCompact K
  safe : K ⊆ GraphRestart.safe
  oblique : K ⊆ MHD.oblique
  cost : 0 < C
  estimate : ∀ T U, Regular T U ε → (∀ x, T x ≤ horizon/ε) →
    Estimates T U K 6 3 73 18 horizon ε C

theorem controlled : ∃ K C, ∀ᶠ ε in 𝓝[>] (0:ℝ), Control ε K C := by
  obtain ⟨ρ,hρ,hs⟩ := GraphRestart.safe_ball
  obtain ⟨r,hr,hk,ho,_,_,h⟩ := estimates_in
    (Filter.mem_of_superset (Metric.closedBall_mem_nhds _ hρ) hs)
  obtain ⟨C,hC,h'⟩ := h 6 3 horizon (1/2) 18 73 (by decide) horizon_pos.le
    (by norm_num) le_rfl (by norm_num [Entry.radius]) (by norm_num)
  refine ⟨Metric.closedBall rest r,C,?_⟩
  filter_upwards [self_mem_nhdsWithin,h'] with ε hε e
  exact ⟨hε,isCompact_closedBall rest r,hk,ho,hC,e⟩

variable {P : ℝ → ℝ → ℝ} {K : Set State} {ε C D L M m s : ℝ}
  {T R : ℝ → ℝ} {U : PlaneRays.Profile}

def Enough (U : PlaneRays.Profile) (m : ℝ) (z : Point) :=
  73 ≤ z.1 → ∀ i, |α U i z| ≤ 18 → m ≤ Bootstrap.J (X U) (α U) i z

theorem Control.gain (c : Control ε K C) (p : Paths P D L M) (hl : 0 ≤ L) (hm : 0 < m) :
    ∃ r > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ T U, Regular T U ε →
      (∀ x, T x ≤ horizon/ε) → (∀ x, P s x < T x) →
      (∀ x, Enough U m (P s x,x)) → Reach ε (fun x => P s x + r) := by
  obtain ⟨B,_,trace⟩ := restart_bounds 6 c.compact c.oblique c.cost.le hm hl
  let d := max D (1+2*horizon/ε)
  obtain ⟨r,hr,step⟩ := GraphRestart.uniform_physical GraphRestart.safe_open
    (Subset.refl _) c.compact c.safe d B L
  refine ⟨r/2,half_pos hr,?_⟩
  intro s hs T U h hcap hi low
  have he := c.estimate T U h hcap
  have hz (x : ℝ) : Below T (P s x,x) := ⟨(p.positive s hs x).le,hi x⟩
  have smooth : ContDiff ℝ ∞ (fun x => U (P s x,x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (h.smooth _ (hz x)).self_of_nhds.comp (f := fun y => (P s y,y)) x
      ((p.smooth s hs).prodMk contDiff_id).contDiffAt
  have jets (x : ℝ) (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ 6+1) : ‖iteratedDeriv k (P s) x‖ ≤ L := by
    cases k with
    | zero => omega
    | succ n => rw [Real.norm_eq_abs]; exact p.jets s hs n (by omega) x
  obtain ⟨V,hv⟩ := step (P s) (fun x => U (P s x,x)) 1 (p.smooth s hs) smooth
    (fun x => (h.physical _ (hz x)).plane.self_of_nhds)
    (fun x => he.bg.states _ (hz x)) (p.deriv_bound hs)
    (fun x hx => he.support (hz x) ((le_max_right _ _).trans hx))
    (fun x hx => p.flat s hs x ((le_max_left _ _).trans hx))
    (fun k hk x => trace _ _ _ _ _ _ _ he _ (p.smooth s hs) x (hz x) (low x)
      (jets x) k (by omega)) (p.jets s hs)
  exact ⟨_,_,h.extend (p.slope s hs) (p.positive s hs) hi hr hv,
    fun _ => add_lt_add_left (half_lt_self hr) _⟩

end MHDFourCusp.Regional
end
