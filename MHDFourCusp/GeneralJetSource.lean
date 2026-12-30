import MHDFourCusp.GeneralJetLift
import MHDFourCusp.GeneralSource

/-!
# Compact coefficient estimates for three sources and their label jets

The variables include the normalized physical waves, the unscaled
state and spacing. The Lipschitz constant covers all three evolution
equations and every family at once.
-/

set_option autoImplicit false
set_option maxHeartbeats 390000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open scoped ContDiff

variable {K : Set State}

def sourceBox (K : Set State) (M : ℝ) : Set Variables :=
  Metric.closedBall (0:ℝ) M ×ˢ K ×ˢ Metric.closedBall (0 : Family → ℝ) M

theorem sourceBox_mem {M : ℝ} {z : Triple Variables} (hu : z.1.2.1 ∈ K) (hz : ‖z‖ ≤ M) :
    z.1 ∈ sourceBox K M := by
  have hm : ‖z.1‖ ≤ M := (le_max_left _ _).trans hz
  have h₁ : ‖z.1.1‖ ≤ M := (le_max_left _ _).trans hm
  have h₂ : ‖z.1.2‖ ≤ M := (le_max_right _ _).trans hm
  have h₃ : ‖z.1.2.2‖ ≤ M := (le_max_right _ _).trans h₂
  simpa only [sourceBox,Set.mem_prod,Metric.mem_closedBall,dist_zero_right] using
    And.intro h₁ (And.intro hu h₃)

theorem source_cost (hk : IsCompact K) (hv : Convex ℝ K) (ho : K ⊆ oblique) (M : ℝ) :
    ∃ C > (0:ℝ), ∀ i, ∀ x y : Triple Variables, x.1.2.1 ∈ K → y.1.2.1 ∈ K →
      ‖x‖ ≤ M → ‖y‖ ≤ M →
      ‖Triple.map (sourceV i) x - Triple.map (sourceV i) y‖ ≤ C * ‖x-y‖ ∧
      ‖Triple.map (sourceJ i) x - Triple.map (sourceJ i) y‖ ≤ C * ‖x-y‖ ∧
      ‖Triple.map (sourceU i) x - Triple.map (sourceU i) y‖ ≤ C * ‖x-y‖ := by
  have hc : IsCompact (sourceBox K M) :=
    (isCompact_closedBall _ _).prod (hk.prod (isCompact_closedBall _ _))
  have hb : Convex ℝ (sourceBox K M) :=
    (convex_closedBall _ _).prod (hv.prod (convex_closedBall _ _))
  refine ((eventually_gt_atTop (0:ℝ)).and ?_).exists
  apply eventually_all.mpr
  intro i
  have h (x : Variables) (hx : x ∈ sourceBox K M) := source_smooth i (z := x) (ho hx.2.1)
  filter_upwards [Triple.lip hc hb (fun x hx => (h x hx).1) M,
    Triple.lip hc hb (fun x hx => (h x hx).2.1) M,
    Triple.lip hc hb (fun x hx => (h x hx).2.2) M] with C hv' hj hu
  intro x y hx hy hx' hy'
  have h₁ := sourceBox_mem hx hx'
  have h₂ := sourceBox_mem hy hy'
  exact ⟨hv' x y h₁ h₂ hx' hy',hj x y h₁ h₂ hx' hy',hu x y h₁ h₂ hx' hy'⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.source_cost
