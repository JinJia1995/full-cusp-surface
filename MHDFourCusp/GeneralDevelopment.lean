import MHDFourCusp.GeneralInitial
import MHDFourCusp.GeneralCompact

/-!
# A common smooth slab in the greatest development

The initial data include a smooth, periodic three-dimensional perturbation
measured on the entire cylinder. We solve with a reference profile varying
with the magnetic field. The development is maximal among all classical
solutions with positive pressure. The small ball is used only on the slab
produced by the Friedrichs construction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp Cusp.FullBoundary Filter Set Topology
open PressureEnergy (Space)
open CartesianEnergy (SmallData)
open Cauchy.Native (Step)
open scoped ContDiff

variable {W : Set State} {g : Cauchy.Datum} {T : ℝ} {U : Cauchy.Field}

/-- The full propagation cone does not depend on the state domain.
Only the range assertion changes when enlarging the domain to Ω. -/
def full (hw : W ⊆ Ω) (d : Development (Cauchy.problem W g)) :
    Development (Cauchy.problem Ω g) where
  dom := d.dom
  sol := d.sol
  nonneg := d.nonneg
  relative := d.relative
  initial := d.initial
  segment := d.segment
  periodic := d.periodic
  shift := d.shift
  safe := fun _ hx => hw (d.safe hx)
  trace := d.trace
  smooth := d.smooth
  solves := d.solves
  complete := d.complete

theorem slab (K : Cauchy.Neighborhood W) (ht : 0 < T)
    (h : Step longitudinal transverse W T (Cauchy.lift g) U)
    (hd : ∀ z, Divergence.datumDiv (MaterialPath.datum g) z = 0) :
    ∃ d : Development (Cauchy.problem Ω g), Greatest d ∧
      d.dom = unionDom (Cauchy.problem Ω g) ∧
      Cauchy.under (fun _ _ => T) ⊆ d.dom ∧
      EqOn d.sol U (Cauchy.under (fun _ _ => T)) ∧
      ∀ z ∈ Cauchy.under (fun _ _ => T), d.sol z ∈ W ∧
        MaterialPath.physicalDiv d z = 0 ∧
        (0 < Cartesian.time 2 z → ContDiffAt ℝ ∞ d.sol z) := by
  let v := (h.regular K).development K (Cauchy.Admissible.flat ht)
  let f := full K.pressure v
  obtain ⟨d,hg,hu,-⟩ := Cauchy.maximal domain_open (Subset.refl Ω) f
  obtain ⟨hi,ha⟩ := hg f
  have h₂ : MaterialPath.InteriorC2 f :=
    fun _ _ _ => h.smooth.contDiffAt.of_le (by decide)
  have hb := MaterialPath.constraint f (Subset.refl Ω) h₂ hd
  refine ⟨d,hg,hu,hi,ha,?_⟩
  intro z hz
  have hm (ht' : 0 < Cartesian.time 2 z) : d.sol =ᶠ[𝓝 z] U :=
    eventually_of_mem (f.nhds_of_pos hz ht') (fun _ hy => ha hy)
  refine ⟨?_,?_,fun ht' => h.smooth.contDiffAt.congr_of_eventuallyEq (hm ht')⟩
  · rw [ha hz]
    exact v.safe hz
  rcases (show 0 ≤ Cartesian.time 2 z from hz.1).eq_or_lt with he|ht'
  · rw [MaterialPath.initial_at d he.symm]
    exact hd _
  rw [MaterialPath.physicalDiv_eq d (hi hz) ht']
  have hh := hb z hz
  rw [MaterialPath.physicalDiv_eq f hz ht'] at hh
  have eq := (hm ht').fderiv_eq (𝕜 := ℝ)
  rw [Divergence.divB_eq ((h.smooth.contDiffAt.congr_of_eventuallyEq
    (hm ht')).differentiableAt (by simp))]
  rw [Divergence.divB_eq (show DifferentiableAt ℝ f.sol z from
    h.smooth.differentiable (by simp) z)] at hh
  simp only [Divergence.spatial,eq]
  exact hh

/-- The threshold on ε is common to all the backgrounds and profiles of
bounded amplitude. For each such central datum the lifespan works for
every member of the entire Sobolev ball of smooth perturbations. -/
theorem smooth_slab (C : ℝ) :
    ∃ r > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ b ∈ fields, ∀ φ : ℝ → State, PlaneProfile φ → (∀ x, ‖φ x‖ ≤ C) →
    ∃ T > (0:ℝ), ∀ N P : ℕ, 6 ≤ N → 1 ≤ P →
    ∀ ξ : Space → State, ContDiff ℝ ∞ ξ → GraphStep.Periods ξ →
      SmallData N P ε ξ → (∀ x, Divergence.datumDiv ξ x = 0) →
    let g := cauchyDatum b φ ε ξ
    ∃ d : Development (Cauchy.problem Ω g), Greatest d ∧
      d.dom = unionDom (Cauchy.problem Ω g) ∧
      Cauchy.under (fun _ _ => T) ⊆ d.dom ∧
      ∀ z ∈ Cauchy.under (fun _ _ => T),
        d.sol z ∈ Metric.ball (background b) r ∧ d.sol z ∈ zone ∧
        MaterialPath.physicalDiv d z = 0 ∧
        (0 < Cartesian.time 2 z → ContDiffAt ℝ ∞ d.sol z) := by
  obtain ⟨r,hr,h⟩ := common_cone
  refine ⟨r,hr,?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝 (0:ℝ), ε * (C+8) < r/2 :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using half_pos hr)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    hsmall.filter_mono nhdsWithin_le_nhds] with ε he he'
  intro b hb φ hφ hC
  let W := Metric.ball (background b) r
  have hz : W ⊆ zone := Metric.ball_subset_closedBall.trans (h b hb).1
  have K : Cauchy.Neighborhood W := ⟨Metric.isOpen_ball,
    fun _ hu => (hz hu).1, fun g => ((h b hb).2 g).2⟩
  obtain ⟨T,hT,solve⟩ := Cauchy.Native.solve MHD.symmetric K.openSet K.pressure
    (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (half_lt_self hr))
    (data_smooth hφ b ε) (data_flat hφ b ε) (GraphStep.budget_nonneg zero_le_one)
  refine ⟨T,hT,?_⟩
  intro N P hN hP ξ hξ hp hmass hdiv g
  have hv (x : Space) : datum b φ ε ξ x ∈ Metric.closedBall (background b) (r/2) :=
    Metric.mem_closedBall.mpr ((datum_bound hC b (by omega) hP he.1 he.2.le
      hmass hξ hp x).trans he'.le)
  obtain ⟨U,hs⟩ := solve _ (Cartesian.lift_smooth (datum_smooth hφ b ε hξ))
    (native_periodic b φ ε hp)
    (native_slice hφ hξ (perturbation_six hN he.1 he.2.le hmass hξ) hv)
  have hs' : Step longitudinal transverse W T (Cauchy.lift g) U := by
    rw [show g = cauchyDatum b φ ε ξ from rfl,lift_eq]
    exact hs
  have hd (x : Space) : Divergence.datumDiv (MaterialPath.datum g) x = 0 := by
    rw [show g = CartesianEnergy.asDatum (datum b φ ε ξ) from rfl,
      CartesianEnergy.unwrap,divergence hφ b ε (hξ.differentiable (by simp) x)]
    exact hdiv x
  obtain ⟨d,hg,hu,hi,_,ha⟩ := slab K hT hs' hd
  exact ⟨d,hg,hu,hi,fun z hy => ⟨(ha z hy).1,hz (ha z hy).1,(ha z hy).2⟩⟩

theorem smooth_slab_compact {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {b : A → ℝ} {φ : A → ℝ → State} {D : ℝ}
    (hb : ∀ p, b p ∈ fields) (h : ∀ p, PlaneProfile (φ p))
    (hf : Continuous (jet h 0)) (hs : ∀ p x, D < |x| → φ p x = 0) :
    ∃ r > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : A, ∃ T > (0:ℝ),
    ∀ N P : ℕ, 6 ≤ N → 1 ≤ P →
    ∀ ξ : Space → State, ContDiff ℝ ∞ ξ → GraphStep.Periods ξ →
      SmallData N P ε ξ → (∀ x, Divergence.datumDiv ξ x = 0) →
    let g := cauchyDatum (b p) (φ p) ε ξ
    ∃ d : Development (Cauchy.problem Ω g), Greatest d ∧
      d.dom = unionDom (Cauchy.problem Ω g) ∧
      Cauchy.under (fun _ _ => T) ⊆ d.dom ∧
      ∀ z ∈ Cauchy.under (fun _ _ => T),
        d.sol z ∈ Metric.ball (background (b p)) r ∧ d.sol z ∈ zone ∧
        MaterialPath.physicalDiv d z = 0 ∧
        (0 < Cartesian.time 2 z → ContDiffAt ℝ ∞ d.sol z) := by
  have hc : Continuous fun z : A × ℝ => iteratedDeriv 0 (φ z.1) z.2 :=
    (hf.comp continuous_fst).eval continuous_snd
  simp only [iteratedDeriv_zero] at hc
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_Icc (a := -D) (b := D)))
    |>.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨r,hr,solve⟩ := smooth_slab (max C 0)
  refine ⟨r,hr,?_⟩
  filter_upwards [solve] with ε he
  intro p
  apply he _ (hb p) _ (h p)
  intro x
  rcases le_or_gt |x| D with hx|hx
  · exact (hC (p,x) ⟨mem_univ _,abs_le.mp hx⟩).trans (le_max_left _ _)
  · rw [hs p x hx,norm_zero]
    exact le_max_right _ _

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.slab
#print axioms MHDFourCusp.MHD.General.smooth_slab
#print axioms MHDFourCusp.MHD.General.smooth_slab_compact
