import MHDFourCusp.TiltedCollarProjection
import MHDFourCusp.TiltedCollarSpectrum
import MHDFourCusp.TiltedCollarTransfer
import MHDFourCusp.CollarChartPullback

/-!
# Open regularity on the lateral boundary

A pointwise C-infinity germ alone need not provide one common open
set for all orders. The attached physical disk gives such a set.
Recover the graph there by uniqueness of the local inverse, and work
inside the common smooth spectral ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp FullBoundary Set Filter Topology
open Cartesian (time spaceProj)
open Fiber (atLabel)
open PressureRows (Chart forward label db pressureX jetAt)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q f : Chart} {x : Point}
  {m : ℕ} {i : Family} {ε κ H s t R A : ℝ} {y : Strip.Point 2}

theorem graph_inherits_smoothness (h : q.Valid x)
    (hu : ContDiffAt ℝ ∞ q.u (q.graph x)) : ContDiffAt ℝ ∞ q.Φ x := by
  have deriv : pressureX q.e.ℓ (jetAt q.u (q.graph x)) ≠ 0 := by
    change q.normalLabel (q.graph x) ≠ 0
    rw [q.normalLabel_inv h]
    exact inv_ne_zero h.positive.ne'
  obtain ⟨c,gauge⟩ := h.coordinate
  have center : forward q.u q.e.ℓ c (q.graph x) = x := by
    change q.graph x + (q.e.ℓ (q.U x) - c - label (q.graph x)) • db = x
    rw [gauge.self_of_nhds,add_sub_cancel_right,q.graph_label,Chart.graph,add_assoc,← add_smul,
      sub_add_sub_cancel,sub_self,zero_smul,add_zero]
  obtain ⟨φ,inv,reg⟩ := Chart.inverse_of_smooth (n := ∞) q.e c (by decide) hu deriv
  have germ : q.Φ =ᶠ[𝓝 (forward q.u q.e.ℓ c (q.graph x))] φ := by
    apply inv.unique (ψ := q.Φ)
    · change ContinuousAt q.Φ (forward q.u q.e.ℓ c (q.graph x))
      rw [center]
      exact h.graph.continuousAt
    · change q.Φ (forward q.u q.e.ℓ c (q.graph x)) = _
      rw [center,q.graph_label]
    · change ∀ᶠ z in 𝓝 (forward q.u q.e.ℓ c (q.graph x)), q.e.ℓ (q.U z) = label z + c
      rw [center]
      exact gauge
  rw [center] at germ reg
  exact reg.congr_of_eventuallyEq germ

theorem Spectrum.open_at (sp : Spectrum κ H) (row : q.e = (fixedEigen i).scaled ε)
    (smooth : Smooth q x) (room : dist (q.args x) (MHD.rest,0) < κ)
    (field : ∀ᶠ p in 𝓝 (q.graph x), ContDiffAt ℝ ∞ q.u p) :
    ∀ᶠ z in 𝓝 x, Smooth q z := by
  have near := (smooth.valid.args_D 0).diff.continuousAt.tendsto.eventually
    (Metric.ball_mem_nhds (q.args x) (sub_pos.mpr room))
  have along := smooth.valid.graph_smooth.continuousAt.tendsto.eventually field
  filter_upwards [smooth.valid_germ,near,along] with z valid hz hu
  have hdist := Metric.mem_ball.mp hz
  have mem : q.args z ∈ spectralBall κ := sp.contains (Metric.mem_closedBall.mpr
    ((dist_triangle _ (q.args x) _).trans (lt_sub_iff_add_lt.mp hdist).le))
  obtain ⟨_,speed,vector⟩ := sp.spec i _ mem
  refine ⟨valid,hu,graph_inherits_smoothness valid hu,?_,?_⟩
  · rw [row]
    exact speed
  · rw [row]
    exact contDiffAt_const.smul vector

theorem Interior.around_ray
    (disk : Interior u f.u s R (6*ε^50) ε A m (foot f s y))
    (field : q.u = f.u) (ht : t ∈ Ioo s (s+6*ε^50))
    (move : |q.Φ (atLabel t y)-f.Φ (atLabel s y)| < R) :
    ∀ᶠ p in 𝓝 (q.graph (atLabel t y)), ContDiffAt ℝ ∞ q.u p := by
  let w := q.graph (atLabel t y)
  have stamp : time 2 w = t := by
    change time 2 (phys y t (q.Φ (atLabel t y))) = t
    rw [phys_as_label,instant]
  have radius : ‖spaceProj 2 w - foot f s y‖ < R := by
    change ‖spaceProj 2 (phys y t (q.Φ (atLabel t y))) - foot f s y‖ < R
    rw [phys_distance]
    exact move
  have st : ∀ᶠ p in 𝓝 w, time 2 p ∈ Ioo s (s+6*ε^50) :=
    (time 2).continuous.continuousAt.tendsto.eventually
      (isOpen_Ioo.eventually_mem (by rw [stamp]; exact ht))
  have dist : ∀ᶠ p in 𝓝 w, ‖spaceProj 2 p - foot f s y‖ < R :=
    (((spaceProj 2).continuous.continuousAt.sub continuousAt_const).norm).eventually_lt
      continuousAt_const radius
  filter_upwards [st,dist] with p hp hdist
  rw [field]
  exact (disk p hp.1.le (by linarith only [hp.2]) hdist.le).2.1

theorem args_by_state (q : Chart) (x z : Point) :
    dist (q.args x) (q.args z) ≤ ‖state q x - state q z‖ := by
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  have right := norm_snd_le (state q x - state q z)
  have geom := (norm_fst_le (state q x - state q z).2).trans right
  exact max_le (norm_fst_le (state q x - state q z))
    ((norm_snd_le (state q x - state q z).2.1).trans geom)

/-- Only the first pulled time word is needed for this estimate. -/
theorem pulled_args_move {F : Point → Point} (hs : 0 ≤ s) (Y : ℝ)
    (reg : ∀ v ∈ Icc 0 s, ContDiffAt ℝ ∞ (state q ∘ F) (atLabel v y))
    (rate : ∀ v ∈ Icc 0 s, ‖jet [none] (state q ∘ F) (atLabel v y)‖ ≤ Y) :
    dist (q.args (F (atLabel s y))) (q.args (F (atLabel 0 y))) ≤ Y*s := by
  let g := fun v => (state q ∘ F) (atLabel v y)
  have direction (v : ℝ) (hv : v ∈ Icc 0 s) :
      HasDerivAt g (jet [none] (state q ∘ F) (atLabel v y)) v := by
    have hd : HasDerivAt (fun r => atLabel r y) Divergence.dt v := by
      simpa only [one_smul] using
        ((hasDerivAt_id' v).smul_const Divergence.dt).add_const (Cartesian.spatial 2 y)
    have comp := ((reg v hv).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hd
    exact comp
  have bound (v : ℝ) (hv : v ∈ Icc 0 s) : ‖deriv g v‖ ≤ Y := by
    rw [(direction v hv).deriv]
    exact rate v hv
  have drift := (convex_Icc (𝕜 := ℝ) (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (direction v hv).differentiableAt) bound
    (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hs] at drift
  exact (args_by_state q _ _).trans drift

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.graph_inherits_smoothness
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Spectrum.open_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Interior.around_ray
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.pulled_args_move
