import MHDFourCusp.GeneralGraphJets
import MHDFourCusp.GraphHomotopy

/-!
# Uniform gain of graph height from positive spacing

A finite derivative bound for the six-jet of the physical trace
follows from the actual solution. The height gain can depend on ε
and the minimal spacing, but is independent of the previous solution
and the point along the path of graphs.
-/

set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile X α)
open PlaneFlow (Below)
open Regional (Paths paste)
open scoped ContDiff

theorem graph_gain {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R A τ L : ℝ}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0)
    (ha : R*17 < A) (ht : 4*A < τ) (hl : 0 ≤ L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p F D H M m, 0 ≤ H → 0 < m → Paths F D H M →
      ∃ r > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, (∀ x, F s x ≤ L/ε) →
      ∀ T U, Patch (b p) (φ p) ε T U → (∀ x, F s x < T x) →
      (∀ x, τ ≤ F s x → ∀ i, |α U i (F s x,x)| ≤ A →
        m ≤ Bootstrap.J (X U) (α U) i (F s x,x)) →
      ∃ V, Patch (b p) (φ p) ε (fun x => F s x + r) V ∧
        ∀ z : PlaneFlow.Point, z.1 ≤ F s z.2 → V =ᶠ[𝓝 z] U := by
  obtain ⟨K,hk,hz,hj⟩ := graph_jets hb hc h hf hr hs 6 ha ht hl
  filter_upwards [hj] with ε jets
  intro p F D H M m hH hm path
  obtain ⟨C,hC,cost⟩ := jets m hm
  let d := max D (R+2*(L/ε)+1)
  obtain ⟨r,hρ,step⟩ := graph_step GraphRestart.safe_open (Subset.refl _)
    hk (hz.trans zone_safe) (b p) d (Physical.traceCost H C (6+1)) H
  refine ⟨r,hρ,?_⟩
  intro s hseg cap T U hu above low
  have below (x : ℝ) : Below T (F s x,x) := ⟨(path.positive s hseg x).le,above x⟩
  have sol := hu.2.2.2.1
  have sm := hu.2.2.2.2
  have smooth : ContDiff ℝ ∞ (fun x => U (F s x,x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (sm _ (below x)).self_of_nhds.comp (f := fun y => (F s y,y)) x
      ((path.smooth s hseg).prodMk contDiff_id).contDiffAt
  have bound (x) := cost p T U hu _ (below x) (cap x) (low x)
  have height (x : ℝ) (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ 6+1) :
      ‖iteratedDeriv k (F s) x‖ ≤ H := by
    cases k with
    | zero => omega
    | succ n => rw [Real.norm_eq_abs]; exact path.jets s hseg n (by omega) x
  have tail (x) (hx : d ≤ |x|) : U (F s x,x) = background (b p) := by
    apply constant_tail (hb p) (hs p) hu.1 hu.2.2.1 sol (below x)
    change R + 2*F s x < |x|
    have hD : R+2*(L/ε)+1 ≤ |x| := (le_max_right _ _).trans hx
    linarith only [hD,cap x]
  obtain ⟨V,hv⟩ := step (F s) (fun x => U (F s x,x)) (path.smooth s hseg) smooth
    (fun x => (sol _ (below x)).plane.self_of_nhds) (fun x => (bound x).1)
    (path.deriv_bound hseg) tail (fun x hx => path.flat s hseg x ((le_max_left _ _).trans hx))
    (fun k hk x => Physical.trace_bounds (path.smooth s hseg) (sm _ (below x))
      hH hC (height x) (bound x).2 k (by omega)) (path.jets s hseg)
  exact ⟨paste (F s) U V,hu.extend (path.slope s hseg) (path.positive s hseg) above hρ hv,
    fun _ hle => hu.old_germ (path.slope s hseg) (path.positive s hseg) above hρ hv hle⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.graph_gain
