import MHDFourCusp.GeneralCompareSum
import MHDFourCusp.GeneralConvex
import MHDFourCusp.GeneralSpacelike
import MHDFourCusp.RegularEnergy

/-!
# One polynomial energy loss for every admissible magnetic field and regular subgraph
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {N P k j n : ℕ} {β ε θ r B L c A C : ℝ} {K : Set State}
  {φ : ℝ → State} {d : PlaneBounds} {R G T : ℝ → ℝ} {τ : Family → ℝ}
  {U V W : Field} {z : Point} {w : PlaneRays.Profile}

theorem common_current :
    ∃ r > (0:ℝ), ∃ K : Set State, ∃ C > (0:ℝ), IsCompact K ∧ Convex ℝ K ∧
      (∀ b ∈ fields, Metric.closedBall (background b) r ⊆ K) ∧ CurrentBounds K (1/2) C := by
  let V := {u : State | u ∈ zone ∧ ∀ l, 1/2 < weight u l}
  have op : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have costs : ∀ᶠ w in 𝓝 u, ∀ l, 1/2 < weight w l := by
      apply eventually_all.mpr
      intro l
      exact continuousAt_const.eventually_lt (weight_smooth hu.1.1.1 l).continuousAt (hu.2 l)
    exact Filter.inter_mem (zone_open.mem_nhds hu.1) costs
  have sub : background '' fields ⊆ V := by
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨background_mem hb,fun l => by rw [weight_background]; norm_num⟩
  obtain ⟨r₀,hr₀,small⟩ := backgrounds_compact.exists_cthickening_subset_open op sub
  let K := Metric.cthickening r₀ (background '' fields)
  have compact : IsCompact K := backgrounds_compact.cthickening
  have convex : Convex ℝ K := backgrounds_convex.cthickening r₀
  obtain ⟨C,hC,h⟩ := current_bounds compact convex (fun _ hu => (small hu).1.1)
    (fun _ hu l => ((small hu).2 l).le) (fun _ hu => ((small hu).1.2.1 0).le)
  exact ⟨r₀,hr₀,K,C,hC,compact,convex,
    fun _ hb => Metric.closedBall_subset_cthickening (mem_image_of_mem background hb) r₀,h⟩

theorem uniform_energy (N : ℕ) (d : PlaneBounds) (hB : 0 < B) (hL : 0 < L) :
    ∃ (F : ℝ) (p : ℕ), 0 < F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {β φ n τ G T w}, β ∈ fields → (∀ y, G y ≤ d.L/ε) →
        General.Reference N n β φ ε B L d τ G T w → Estimate N ε F p G w := by
  obtain ⟨r,hr,K,Q,hQ,hk,hv,hsub,hb⟩ := common_current
  obtain ⟨A,hA,ht⟩ := tame hk hv hb.positive N (planePower N) hL.le
  let M := sumCost (Orders N) (1/2) Q (A*(1+N))
  have hm : 0 < M := sumCost_pos _ (by norm_num) hQ (by positivity)
  have hd := d.positive.2.2.2.1
  obtain ⟨p,hp⟩ := uniform_damping (by positivity : 0 < M*(B+1)) hd
  refine ⟨8*Q/(1/2),p+losses N*N*2,by positivity,?_⟩
  filter_upwards [hp,nearby_uniform hr L] with ε power hs β φ n τ G T w hβ hG g R θ V hi b i0
  have col := collect hb ht hA hs.1 hs.2.1 hs.2.2 hB (hsub β hβ) g hi b
  have hh := power τ g.times
  rw [← constant_scale] at hh
  have ub (y : ℝ) : R y ≤ d.L/ε :=
    ((hi.margin y).trans (sub_lt_self _ (half_pos (pow_pos hs.1 50)))).le.trans (hG y)
  rw [pow_add]
  exact col.estimate hb ub (pow_pos hs.1 p) hh i0

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.common_current
#print axioms MHDFourCusp.MHD.General.Comparison.uniform_energy
