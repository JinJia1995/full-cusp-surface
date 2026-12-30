import MHDFourCusp.HighUnits

/-!
# Smooth germs at the incoming physical point

A sample gives smoothness at a single physical point. We also need it
in a neighborhood for the comparison of jets. The original pressure
chart is an open map at the center, since its longitudinal derivative
is the strictly positive reference spacing.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Set Topology
open MHD MHD.PressureWord
open MHD.PressureRows (label db)
open Regional
open scoped ContDiff

variable {i : Family} {ρ L B : ℝ}

theorem anchor_open (c : Sample i ρ L B) :
    Filter.map c.G (𝓝 c.p) = 𝓝 c.z := by
  have hΦ : ContDiffAt ℝ ∞ c.w.Φ (planeProj c.p) := by
    rw [c.proj]
    exact (c.w.smooth_Φ c.v c.box).contDiffAt c.inside
  have hg : ContDiffAt ℝ ∞ c.G c.p := contDiffAt_id.add
    (((hΦ.comp c.p planeProj.contDiff.contDiffAt).sub label.contDiff.contDiffAt).smul
      contDiffAt_const)
  have hin : Function.Injective (fderiv ℝ c.G c.p) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hb := ha
    change PressureRows.D a c.G c.p = 0 at hb
    rw [(c.G_D a).value] at hb
    obtain ⟨t,rfl⟩ : ∃ t : ℝ, a = t • db :=
      ⟨-(PressureRows.D (planeProj a) c.w.Φ c.v - label a),by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hb⟩
    have hdb : fderiv ℝ c.G c.p db = c.w.J c.v • db :=
      (c.spatial_D 0).value.trans (if_pos rfl)
    rw [map_smul,hdb] at ha
    have hh := congrArg label ha
    simp only [map_smul,PressureRows.label_b,smul_eq_mul,mul_one,map_zero] at hh
    rw [(mul_eq_zero.mp hh).resolve_right c.J_bounds.1.ne',zero_smul]
  obtain ⟨A,hA⟩ := Cusp.Branch.derivative_equiv _ hin
  have hs : HasStrictFDerivAt c.G (A : Point →L[ℝ] Point) c.p := by
    rw [hA]
    exact hg.hasStrictFDerivAt (by simp)
  exact hs.map_nhds_eq_of_equiv.trans (congrArg (𝓝 ·) c.G_point)

theorem anchor_smooth (c : Sample i ρ L B) :
    ∀ᶠ z in 𝓝 c.z, ContDiffAt ℝ ∞ c.u.sol z ∧ ContDiffAt ℝ ∞ c.d.sol z := by
  rw [← anchor_open c,eventually_map]
  have ht : ∀ᶠ z in 𝓝 c.p, Cartesian.time 2 z ∈ interior (Times c.ε c.τ i) :=
    (Cartesian.time 2).continuous.continuousAt.eventually
      (isOpen_interior.mem_nhds (by rw [Sample.p,FullAtlas.time_event]; exact c.hs))
  have hb : ∀ᶠ z in 𝓝 c.p, |label z| < ρ :=
    label.continuous.abs.continuousAt.eventually_lt continuousAt_const
      (by rw [Sample.p]; simpa only [label,FullAtlas.long_event] using c.label)
  filter_upwards [ht,hb] with z hs hl
  have htime := interior_subset hs
  have hsite := c.g.box htime hl.le
  rw [c.G_base]
  exact ⟨(c.g.points _ htime _ hl.le _).smooth,
    (Reference.smooth_physical c.h.ready c.h.plane c.w hsite
      (c.g.incoming _ htime).2 _).1⟩

theorem centered_tendsto (z : Point) (r : ℝ) :
    Tendsto (fun h : Point => z+r • h) (𝓝 0) (𝓝 z) := by
  simpa using (continuous_const.add (continuous_const.smul continuous_id) :
    Continuous (fun h : Point => z+r • h)).tendsto 0

theorem physical_local {z : Point} {U : Point → State}
    (hu : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ U x) (r : ℝ) :
    ∀ᶠ h in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (physical z r U) h := by
  filter_upwards [(centered_tendsto z r).eventually hu] with h hh
  exact hh.comp (f := fun y : Point => z+r • y) h
    (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id))

theorem augmented_local {z : Point} {U : Point → State}
    (hu : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ U x) (r j ε : ℝ) :
    ∀ᶠ h in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (augmented z r j ε U) h := by
  filter_upwards [physical_local hu r] with h hh
  exact hh.prodMk (contDiffAt_const.smul (hh.sub contDiffAt_const))

theorem actual_local (c : Sample i ρ L B) :
    ∀ᶠ h in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (actual c) h :=
  augmented_local ((anchor_smooth c).mono fun _ h => h.1) _ _ _

theorem plane_local (c : Sample i ρ L B) :
    ∀ᶠ h in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (plane c) h :=
  augmented_local ((anchor_smooth c).mono fun _ h => h.2) _ _ _

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
