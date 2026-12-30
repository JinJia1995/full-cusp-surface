import MHDFourCusp.GraphDomain
import FriedrichsNativeRegularStep

/-!
# Local smooth existence from the upstream Friedrichs construction

Take the period of each transverse coordinate to be 2π. The reference
profile in the norm is allowed to be an arbitrary smooth function
constant on the two tails. No simple-wave assumption is used.
-/

set_option autoImplicit false
namespace MHDFourCusp.Cauchy.Native
open Cusp Cusp.Cartesian Cusp.StripNorm Cusp.FullAtlas
open Filter Set
open scoped ContDiff Topology
noncomputable section

def period (_ : Fin 2) : ℝ := 2 * Real.pi
theorem pos (i : Fin 2) : 0 < period i := mul_pos (by norm_num) Real.pi_pos

abbrev ax := axes zero_lt_one period pos
abbrev volume := cylinderVolume zero_lt_one period pos
abbrev Matrix := MHD.State → MHD.State →L[ℝ] MHD.State

structure Step (A : Matrix) (D : Fin 2 → Matrix) (G : Set MHD.State)
    (r : ℝ) (g U : Field) : Prop where
  smooth : ContDiff ℝ ∞ U
  periodic : ∀ i, Function.Periodic U (period i • e (some i.succ))
  trace : ∀ z, time 2 z = 0 → U z = g z
  safe : ∀ z, |time 2 z| < r → U z ∈ G
  equation : ∀ z, |time 2 z| < r →
    Reg.PhysicalEquation e none (some 0) (fun i : Fin 2 => some i.succ) (directions D) A U z

variable {A : Matrix} {D : Fin 2 → Matrix} {G H : Set MHD.State}
  {B r : ℝ} {f : ℝ → MHD.State}

theorem solve (sys : Branch.Symmetric A D MHD.metric MHD.Ω)
    (ho : IsOpen G) (hG : G ⊆ MHD.Ω) (hc : IsCompact H) (hH : H ⊆ G)
    (hf : ContDiff ℝ ∞ f)
    (flat : ∃ R : ℝ, ∀ x y : ℝ, (R ≤ x ∧ R ≤ y) ∨ (x ≤ -R ∧ y ≤ -R) → f x = f y)
    (hB : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : Field, ContDiff ℝ ∞ g →
      (∀ i, Function.Periodic g (ax.period i)) →
      SliceBound ax volume (f ∘ longitudinal 2) H g 0 B → ∃ U, Step A D G r g U := by
  obtain ⟨r,hr,J,_,hJG,_,_,solve⟩ := LocalConstruction.native_regular_step
    zero_lt_one period pos A D MHD.metric sys ho hG hc hH f hf flat B hB
  refine ⟨r,hr,?_⟩
  intro g hg gp gb
  obtain ⟨U,step⟩ := solve 0 g hg gp gb
  refine ⟨U,step.smooth,fun i => ?_,step.trace,?_,?_⟩
  · rw [← axes_period zero_lt_one period pos i]
    exact step.per i
  · intro z hz
    have ht : time 2 z ∈ Icc (0-r) (0+r) := by
      simpa using (show time 2 z ∈ Icc (-r) r from abs_le.mp hz.le)
    obtain ⟨x,Δ,he,per,_⟩ := ax.cylinder_pair (axes_span zero_lt_one period pos)
      step.per step.per z
    exact hJG ((congrArg U he |>.trans (per _)).symm ▸ (step.bounded _ ht).1 x)
  · intro z hz
    exact step.equation z (by simpa using abs_lt.mp hz)

theorem Step.regular {g : Datum} {U : Field}
    (h : Step MHD.longitudinal MHD.transverse G r (lift g) U) (K : Neighborhood G) :
    Regular G g (fun _ _ => r) U := by
  have hs (p) (hp : p ∈ under (fun _ _ => r)) : |time 2 p| < r := by
    rw [abs_of_nonneg hp.1]; exact hp.2
  refine ⟨fun p hp => h.safe p (hs p hp),?_,?_,?_,?_⟩
  · intro x y
    rw [h.trace _ (time_event _ _ _)]
    simp [lift]
  · intro i p _
    exact h.periodic i p
  · intro p _
    exact (h.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.contDiffWithinAt
  · intro p hp _
    exact (MHD.equations_iff (K.pressure (h.safe p (hs p hp))) _ _).mp (h.equation p (hs p hp))

theorem initial_profile (sys : Branch.Symmetric A D MHD.metric MHD.Ω)
    (ho : IsOpen G) (hG : G ⊆ MHD.Ω) (hc : IsCompact H) (hH : H ⊆ G)
    (hf : ContDiff ℝ ∞ f) (hs : ∀ x, f x ∈ H)
    (flat : ∃ R : ℝ, ∀ x y : ℝ, (R ≤ x ∧ R ≤ y) ∨ (x ≤ -R ∧ y ≤ -R) → f x = f y) :
    ∃ r : ℝ, 0 < r ∧ ∃ U, Step A D G r (f ∘ longitudinal 2) U := by
  obtain ⟨r,hr,solve⟩ := solve sys ho hG hc hH hf flat (le_refl 0)
  refine ⟨r,hr,solve _ (hf.comp (longitudinal 2).contDiff) ?_ ?_⟩
  · intro i z
    simp only [Function.comp_apply, ax, axes_period, map_add, map_smul]
    simp [Cartesian.longitudinal,e,Pi.single_apply]
  · refine ⟨fun z => hs _,?_,?_⟩ <;> simp [Entry.spatialDensity]

theorem data_in_ball {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ x, MHD.data ε x ∈ Metric.closedBall MHD.rest ρ := by
  obtain ⟨C,hC⟩ := MHD.profile_compact.exists_bound_of_continuous MHD.profile_smooth.continuous
  have hh : Continuous (fun ε : ℝ => ‖ε‖ * C) := continuous_id.norm.mul continuous_const
  filter_upwards [hh.continuousAt.preimage_mem_nhds
    (gt_mem_nhds (by simpa using hρ : ‖(0:ℝ)‖ * C < ρ))] with ε h x
  simp only [Metric.mem_closedBall,dist_eq_norm,MHD.data,add_sub_cancel_left,norm_smul]
  exact (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)).trans
    (show ‖ε‖ * C < ρ from h).le

def unperturbed (ε : ℝ) : Datum := fun x _ => MHD.data ε x

theorem solution_from_data :
    ∃ ρ : ℝ, 0 < ρ ∧ Neighborhood (Metric.ball MHD.rest ρ) ∧
      ∀ᶠ ε in 𝓝 (0:ℝ), ∃ r : ℝ, 0 < r ∧ ∃ U : Field,
        ContDiff ℝ ∞ U ∧ Regular (Metric.ball MHD.rest ρ) (unperturbed ε) (fun _ _ => r) U := by
  obtain ⟨ρ,hρ,K⟩ := neighborhood_exists
  refine ⟨ρ,hρ,K,?_⟩
  filter_upwards [data_in_ball (half_pos hρ)] with ε h
  have hs : ContDiff ℝ ∞ (MHD.data ε) :=
    contDiff_const.add (contDiff_const.smul MHD.profile_smooth)
  have hf : ∀ x, 1 ≤ |x| → MHD.data ε x = MHD.rest := by
    intro x hx
    simp [MHD.data,MHD.profile_outside hx]
  obtain ⟨r,hr,U,hU⟩ := initial_profile MHD.symmetric K.openSet K.pressure
    (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (half_lt_self hρ)) hs h
    ⟨1,fun x y hxy => (hf x (by rw [le_abs]; rcases hxy with a|a; left; linarith [a.1,a.2]; right; linarith [a.1,a.2])).trans
      (hf y (by rw [le_abs]; rcases hxy with a|a; left; linarith [a.1,a.2]; right; linarith [a.1,a.2])).symm⟩
  exact ⟨r,hr,U,hU.smooth,hU.regular K⟩

/-- The same explicit datum has a greatest full-cone development in a
fixed state ball. The local existence time here can depend on ε. -/
theorem greatest_from_data :
    ∃ ρ : ℝ, 0 < ρ ∧ Neighborhood (Metric.ball MHD.rest ρ) ∧
      ∀ᶠ ε in 𝓝 (0:ℝ),
        let P := problem (Metric.ball MHD.rest ρ) (unperturbed ε)
        ∃ d : FullBoundary.Development P, FullBoundary.Greatest d ∧
          d.dom = FullBoundary.unionDom P ∧ ∃ r : ℝ, 0 < r ∧
            under (fun _ _ => r) ⊆ d.dom := by
  obtain ⟨ρ,hρ,K,h⟩ := solution_from_data
  refine ⟨ρ,hρ,K,?_⟩
  filter_upwards [h] with ε he
  obtain ⟨r,hr,_,_,hU⟩ := he
  let d₀ := hU.development K (Admissible.flat hr)
  obtain ⟨d,hd,hd',_⟩ := maximal K.openSet K.pressure d₀
  exact ⟨d,hd,hd',r,hr,(hd d₀).1⟩

end
end MHDFourCusp.Cauchy.Native
