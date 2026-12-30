import MHDFourCusp.MaterialC1Bound

/-!
# Uniform velocity control on interior portions of a Cauchy path

The bound on the first jet is chosen on the whole closed path, using
the within derivative at the initial time. Only the radius of the tube
is chosen on a smaller, strictly interior time interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8100
noncomputable section
namespace MHDFourCusp.MHD.MaterialPath

open Cusp Cusp.FullBoundary Cusp.Cartesian Filter Set Topology
open Divergence Divergence.Average

variable {W : Set State} {g : Cauchy.Datum} {d : Development (Cauchy.problem W g)}
    {x : Space 2} {γ : ℝ → Space 2} {a b t r C ν : ℝ}

theorem Path.jet_bound (h : Path d x γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo 0 (time 2 x), ‖fderiv ℝ d.sol (γ t)‖ < C := by
  have cont : ContinuousOn (fderivWithin ℝ d.sol (world 2)) d.dom := by
    intro z hz
    exact ((d.smooth z hz).fderivWithin_right (m := 0) world_unique (by decide)
      (d.nonneg hz)).continuousWithinAt.mono d.nonneg
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (cont.comp h.cont h.live)
  refine ⟨|D|+1,by positivity,?_⟩
  intro t ht
  have bound := hD t (Ioo_subset_Icc_self ht)
  have pos : 0 < time 2 (γ t) := (h.clock _ (Ioo_subset_Icc_self ht)).symm ▸ ht.1
  rw [Function.comp_apply,fderivWithin_of_mem_nhds (world_nhds pos)] at bound
  exact lt_of_le_of_lt (bound.trans (le_abs_self _)) (lt_add_one _)

theorem Path.at_center (h : Path d x γ) (ht : t ∈ Ioo 0 (time 2 x)) :
    ContDiffAt ℝ 1 d.sol (γ t) ∧ physicalDiv d (γ t) = divB d.sol (γ t) := by
  have live := h.live (Ioo_subset_Icc_self ht)
  have pos : 0 < time 2 (γ t) := by rw [h.clock _ (Ioo_subset_Icc_self ht)]; exact ht.1
  exact ⟨(d.smooth _ live).contDiffAt (world_nhds pos),physicalDiv_eq d live pos⟩

private theorem local_control (hw : W ⊆ Ω) (h : Path d x γ)
    (ht : t ∈ Ioo 0 (time 2 x)) (hC : ‖fderiv ℝ d.sol (γ t)‖ < C) :
    ∀ᶠ z in 𝓝 (γ t), ContDiffAt ℝ 1 d.sol z ∧ SolvesAt d.sol z ∧
      ‖fderiv ℝ d.sol z‖ ≤ C := by
  have live := h.live (Ioo_subset_Icc_self ht)
  have pos : 0 < time 2 (γ t) := by rw [h.clock _ (Ioo_subset_Icc_self ht)]; exact ht.1
  have cont := (((h.at_center ht).1.fderiv_right (m := 0) (by simp)).continuousAt).norm
  filter_upwards [d.nhds_of_pos live pos, solves_near d hw live pos,
    (time 2).continuous.continuousAt.eventually (lt_mem_nhds pos),
    cont.eventually (gt_mem_nhds hC)] with z hz hs ht' hb
  exact ⟨(d.smooth _ hz).contDiffAt (world_nhds ht'),hs,le_of_lt hb⟩

theorem Path.tube (h : Path d x γ) (hw : W ⊆ Ω)
    (hC : ∀ t ∈ Ioo 0 (time 2 x), ‖fderiv ℝ d.sol (γ t)‖ < C)
    (sub : Icc a b ⊆ Ioo 0 (time 2 x)) (hν : 0 < ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Icc a b, ∀ z ∈ Metric.closedBall (γ s) r,
      (ContDiffAt ℝ 1 d.sol z ∧ SolvesAt d.sol z ∧ ‖fderiv ℝ d.sol z‖ ≤ C) ∧
        |divB d.sol z-divB d.sol (γ s)| ≤ ν := by
  let offset := fun w : ℝ × Space 2 => γ w.1+w.2
  let base := fun w : ℝ × Space 2 => γ w.1
  let good := {w : ℝ × Space 2 |
    (ContDiffAt ℝ 1 d.sol (offset w) ∧ SolvesAt d.sol (offset w) ∧
      ‖fderiv ℝ d.sol (offset w)‖ ≤ C) ∧
        |divB d.sol (offset w)-divB d.sol (base w)| ≤ ν}
  have cover : Icc a b ×ˢ ({0} : Set (Space 2)) ⊆ interior good := by
    rintro ⟨s,z⟩ ⟨hs,hz⟩
    obtain rfl : z = 0 := hz
    have hi := sub hs
    have hb : ContinuousAt base (s,0) :=
      (h.ode s hi).continuousAt.comp (f := Prod.fst) (x := (s,0)) continuous_fst.continuousAt
    have ho : ContinuousAt offset (s,0) := hb.add continuous_snd.continuousAt
    have eq : offset (s,0) = γ s := add_zero _
    have hD := div_cont (h.at_center hi).1
    have hD' : ContinuousAt (divB d.sol) (offset (s,0)) := eq.symm ▸ hD
    have he := ((hD'.comp ho).sub (hD.comp (f := base) (x := (s,0)) hb)).abs
    have lt : |divB d.sol (offset (s,0))-divB d.sol (base (s,0))| < ν := by
      simpa only [eq,base,sub_self,abs_zero] using hν
    have H := local_control hw h hi (hC s hi)
    rw [← eq] at H
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ho.eventually H,he.eventually (gt_mem_nhds lt)] with w hw' hlt
    exact ⟨hw',le_of_lt hlt⟩
  obtain ⟨V,U,_,hU,hV,h₀,hVU⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior cover
  obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (h₀ (mem_singleton 0)))
  refine ⟨r,hr,?_⟩
  intro s hs z hz
  have hsub : z-γ s ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact hz
  have hg : (s,z-γ s) ∈ good := interior_subset (hVU ⟨hV hs,hrU hsub⟩)
  simpa only [good,mem_setOf_eq,offset,base,add_sub_cancel] using hg

theorem tube_speed {p : Divergence.Point} {U : Field} (hr : 0 < r) (hC : 0 < C)
    (bound : ∀ z ∈ Metric.closedBall p r, ContDiffAt ℝ 1 U z ∧ ‖fderiv ℝ U z‖ ≤ C)
    (y) (hy : y ∈ K) (i : Fin 3) :
    |U (sample p r y) (v i)-U p (v i)| ≤ C*r := by
  have hdist := sample_dist p hr.le hy
  have hm := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (bound z hz).1.differentiableAt le_rfl) (fun z hz => (bound z hz).2)
    (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr hdist)
  rw [← dist_eq_norm] at hm
  exact (PiLp.norm_apply_le (U (sample p r y)-U p) (v i)).trans
    (hm.trans (mul_le_mul_of_nonneg_left hdist hC.le))

end MHDFourCusp.MHD.MaterialPath
end
#print axioms MHDFourCusp.MHD.MaterialPath.Path.tube
