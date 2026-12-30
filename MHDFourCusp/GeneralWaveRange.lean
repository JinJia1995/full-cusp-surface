import MHDFourCusp.TiltedMovingBranch
import MHDFourCusp.TiltedMovingWaveRange

/-!
# Simultaneous sign, spectral gap and group factor on a compact family of plane states
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureRows (Eigen Args)


open scoped ContDiff
open PressureRows (Eigen)

theorem branch_sign_at (i : Family) {U₀ : State} {e₀ : Eigen} {d₀ : ℝ} (h : e₀.Magnetosonic i U₀ d₀) (hu : U₀ ∈ oblique) :
    ∀ᶠ x : Args in 𝓝 (U₀,0), 0 < i.sign * relative e₀ x ∧
      0 < i.branch * ((relative e₀ x)^2 - alfvenSq (unit x.2) x.1) := by
  let y : Args := (U₀,0)
  have eq : relative e₀ y = relSpeed i U₀ := by
    change homogeneous e₀ U₀ (unit 0) - velocity (unit 0) U₀ = _
    have flat : e₀.speed (U₀,0) = eigenvalue i U₀ :=
      h.flat.self_of_nhds.1
    rw [homogeneous,slope_unit,unit_zero,flat,eigenvalue,(rest_unit _).1]
    simp [length]
  have mag : alfvenSq (unit y.2) y.1 = alfven U₀ := by
    change alfvenSq (unit 0) U₀ = _
    rw [alfvenSq,(rest_unit _).2]; rfl
  have speed : ContinuousAt e₀.speed y :=
    h.smooth.self_of_nhds.1.continuousAt
  have c := relative_continuous speed
  have a : ContinuousAt (fun x => i.sign * relative e₀ x) y :=
    continuousAt_const.mul c
  have b : ContinuousAt (fun x => i.branch *
      ((relative e₀ x)^2 - alfvenSq (unit x.2) x.1)) y :=
    continuousAt_const.mul ((c.pow 2).sub (alfven_continuous hu.1))
  have h₁ : 0 < i.sign * relative e₀ y := by rw [eq]; exact sign_relSpeed i hu
  have h₂ : 0 < i.branch * ((relative e₀ y)^2 - alfvenSq (unit y.2) y.1) := by
    rw [eq,mag,relSpeed_sq i hu]
    exact (sqSpeed_order i hu).2
  exact (continuousAt_const.eventually_lt a h₁).and (continuousAt_const.eventually_lt b h₂)

theorem group_near_at (i : Family) {U₀ : State} {e₀ : Eigen} {d₀ : ℝ} (h : e₀.Magnetosonic i U₀ d₀) :
    ∀ᶠ y : Args × Angles in 𝓝 ((U₀,0),0),
      1/2 < groupFactor e₀ y.1 y.2 ∧ groupFactor e₀ y.1 y.2 < 3/2 := by
  let o : Args × Angles := ((U₀,0),0)
  let f := fun y : Args × Angles => groupFactor e₀ y.1 y.2
  have reg : ContDiffAt ℝ ∞ e₀.speed o.1 :=
    h.smooth.self_of_nhds.1
  have id : ContDiffAt ℝ ∞ (fun y : Args × Angles => y) o := contDiffAt_id
  have d := (reg.fderiv_right (m := ∞) (by simp)).comp o id.fst
  have h : ContDiffAt ℝ ∞ f o :=
    contDiffAt_const.add (d.clm_apply (contDiffAt_const.prodMk id.snd))
  have eq : f o = 1 := by
    change 1 + fderiv ℝ e₀.speed o.1 (0 : Args) = 1
    rw [map_zero,add_zero]
  exact (continuousAt_const.eventually_lt h.continuousAt (show (1:ℝ)/2 < f o by rw [eq]; norm_num)).and
    (h.continuousAt.eventually_lt continuousAt_const (show f o < (3:ℝ)/2 by rw [eq]; norm_num))

def Direction (i : Family) (e : Eigen) (x : Args) (w : Angles) : Prop :=
  0 < i.sign * relative e x ∧
  0 < i.branch * ((relative e x)^2 - alfvenSq (unit x.2) x.1) ∧
  1/2 < groupFactor e x w ∧ groupFactor e x w < 3/2

def Oriented (i : Family) (e : Eigen) (U : State) (M ε : ℝ) : Prop :=
  ∀ x : Args, ∀ w : Angles, dist x (U,0) ≤ ε^5+M*ε → ‖w‖ ≤ ε → Direction i e x w

theorem oriented_compact (i : Family) {e : Eigen} {d : ℝ} {K : Set State} (M : ℝ)
    (compact : IsCompact K) (live : ∀ U ∈ K, e.Magnetosonic i U d ∧ U ∈ oblique) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ U ∈ K, ∀ a : ℝ, Oriented i (e.scaled a) U M ε := by
  let f : State → Args × Angles := fun U => ((U,0),0)
  let S := {z : Args × Angles | Direction i e z.1 z.2}
  have good : f '' K ⊆ _root_.interior S := by
    rintro _ ⟨U,hU,rfl⟩
    rw [mem_interior_iff_mem_nhds]
    obtain ⟨h,hu⟩ := live U hU
    have fst : Tendsto Prod.fst (𝓝 (f U)) (𝓝 (U,(0 : PressureRows.Slopes))) :=
      continuous_fst.continuousAt
    filter_upwards [fst.eventually (branch_sign_at i h hu),group_near_at i h] with z sign g
    exact ⟨sign.1,sign.2,g⟩
  have c := compact.image (show Continuous f by unfold f; fun_prop)
  obtain ⟨r,hr,sub⟩ := c.exists_cthickening_subset_open isOpen_interior good
  have tiny : ∀ᶠ ε : ℝ in 𝓝 0, max (ε^5+M*ε) ε < r :=
    (show ContinuousAt (fun ε : ℝ => max (ε^5+M*ε) ε) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hr)
  filter_upwards [tiny.filter_mono nhdsWithin_le_nhds] with ε small U hU a x w hx hw
  have mem : (x,w) ∈ Metric.closedBall (f U) r := by
    rw [Metric.mem_closedBall,Prod.dist_eq]
    change max (dist x (U,0)) (dist w 0) ≤ r
    rw [dist_zero_right]
    exact (max_le_max hx hw).trans small.le
  have h := _root_.interior_subset (sub (Metric.closedBall_subset_cthickening
    (mem_image_of_mem f hU) r mem))
  exact h

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.branch_sign_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.group_near_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.oriented_compact
