import MHDFourCusp.TiltedRestart27Line
import MHDFourCusp.RestartTimePaste

/-! Define one pressure graph by the unique root in a specified
longitudinal interval. A local smooth pressure inverse agrees
with this graph as a germ when it uses the same level and stays
strictly inside the interval. The choice preserves periodicity. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows.Chart
open Cusp Set Filter Topology
open Divergence (Point Field Scalar)
open MHD.PressureEnergy (Box)
open scoped ContDiff Topology

def intervalRoot (u : Field) (e : Eigen) (c : ℝ) (L R : Scalar) (z : Point) (x : ℝ) : Prop :=
  x ∈ Ioo (L z) (R z) ∧ e.ℓ (u (atLong z x)) = label z+c

noncomputable def intervalPosition (u : Field) (e : Eigen) (c : ℝ) (L R : Scalar) (z : Point) : ℝ := by
  classical exact if h : ∃! x, intervalRoot u e c L R z x then h.exists.choose else label z

theorem intervalPosition_root {u : Field} {e : Eigen} {c : ℝ} {L R : Scalar} {z : Point}
    (h : ∃! x, intervalRoot u e c L R z x) :
    intervalRoot u e c L R z (intervalPosition u e c L R z) := by
  classical
  unfold intervalPosition
  rw [dif_pos h]
  exact h.exists.choose_spec

theorem intervalPosition_eq {u : Field} {e : Eigen} {c : ℝ} {L R : Scalar} {z : Point} {x : ℝ}
    (h : ∃! x, intervalRoot u e c L R z x) (hx : intervalRoot u e c L R z x) :
    intervalPosition u e c L R z = x :=
  ExistsUnique.unique h (intervalPosition_root h) hx

theorem forward_atLong_of_root {u : Field} {e : Eigen} {c : ℝ} {L R : Scalar} {z : Point} {x : ℝ}
    (hx : intervalRoot u e c L R z x) : forward u e.ℓ c (atLong z x) = z := by
  unfold forward
  rw [hx.2,add_sub_cancel_right,atLong_label]
  unfold atLong
  rw [add_assoc,← add_smul,sub_add_sub_cancel,sub_self,zero_smul,add_zero]

theorem intervalPosition_agrees {u : Field} {e : Eigen} {c : ℝ} {L R φ : Scalar} {z : Point}
    (hL : ContinuousAt L z) (hR : ContinuousAt R z)
    (hφ : ContinuousAt φ z) (hInside : φ z ∈ Ioo (L z) (R z))
    (hLevel : ∀ᶠ w in 𝓝 z, e.ℓ (u (atLong w (φ w))) = label w+c)
    (hUnique : ∀ᶠ w in 𝓝 z, ∀ x y, intervalRoot u e c L R w x →
      intervalRoot u e c L R w y → x = y) :
    intervalPosition u e c L R =ᶠ[𝓝 z] φ := by
  filter_upwards [hL.eventually_lt hφ hInside.1,hφ.eventually_lt hR hInside.2,hLevel,hUnique] with
    w hl hr he hu
  have h : intervalRoot u e c L R w (φ w) := ⟨⟨hl,hr⟩,he⟩
  exact intervalPosition_eq ⟨φ w,h,fun y hy => hu y (φ w) hy h⟩ h

theorem intervalRoot_unique {u : Field} {e : Eigen} {c : ℝ} {L R : Scalar} {z : Point}
    (hmono : StrictMonoOn (fun x => e.ℓ (u (atLong z x))) (Icc (L z) (R z))) :
    ∀ x y, intervalRoot u e c L R z x → intervalRoot u e c L R z y → x = y := by
  intro x y hx hy
  exact hmono.injOn (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hy.1) (hx.2.trans hy.2.symm)

theorem intervalRoot_of_crossing {u : Field} {e : Eigen} {c : ℝ} {L R : Scalar} {z : Point}
    (hL : e.ℓ (u (atLong z (L z))) < label z+c)
    (hR : label z+c < e.ℓ (u (atLong z (R z))))
    (hLR : L z ≤ R z)
    (hcont : ContinuousOn (fun x => e.ℓ (u (atLong z x))) (Icc (L z) (R z)))
    (hmono : StrictMonoOn (fun x => e.ℓ (u (atLong z x))) (Icc (L z) (R z))) :
    ∃! x, intervalRoot u e c L R z x := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hLR hcont (show label z+c ∈ _ from ⟨hL.le,hR.le⟩)
  have hroot : intervalRoot u e c L R z x := ⟨⟨hx.1.lt_of_ne (by
    intro h; rw [h] at hL; exact hL.ne he),hx.2.lt_of_ne (by
    intro h; rw [← h] at hR; exact hR.ne he.symm)⟩,he⟩
  exact ⟨x,hroot,fun y hy => intervalRoot_unique hmono y x hy hroot⟩

theorem intervalRoot_of_positive_derivative {u : Field} {e : Eigen} {c : ℝ}
    {L R : Scalar} {z : Point}
    (hL : e.ℓ (u (atLong z (L z))) < label z+c)
    (hR : label z+c < e.ℓ (u (atLong z (R z))))
    (hLR : L z ≤ R z)
    (hcont : ContinuousOn (fun x => e.ℓ (u (atLong z x))) (Icc (L z) (R z)))
    (hderiv : ∀ x ∈ Ioo (L z) (R z), 0 < deriv (fun y => e.ℓ (u (atLong z y))) x) :
    ∃! x, intervalRoot u e c L R z x := by
  apply intervalRoot_of_crossing hL hR hLR hcont
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont (by simpa only [interior_Icc] using hderiv)

theorem intervalPosition_periodic {u : Field} {e : Eigen} {c : ℝ} {L R : Scalar}
    {B : Box} (j : Fin 2)
    (hu : Function.Periodic u (B.shift j)) (hL : Function.Periodic L (B.shift j))
    (hR : Function.Periodic R (B.shift j)) :
    Function.Periodic (intervalPosition u e c L R) (B.shift j) := by
  classical
  intro z
  have hlabel : label (z+B.shift j) = label z := by
    rw [map_add,Box.shift,map_smul]
    have hz : label (MHD.PressureEnergy.vec (.y j)) = 0 := label_y j
    rw [hz,smul_zero,add_zero]
  have hAt (x : ℝ) : atLong (z+B.shift j) x = atLong z x+B.shift j := by
    simp only [atLong,hlabel]
    abel
  have hiff (x : ℝ) : intervalRoot u e c L R (z+B.shift j) x ↔ intervalRoot u e c L R z x := by
    simp only [intervalRoot,hL z,hR z,hlabel,hAt,hu (atLong z x)]
  by_cases hz : ∃! x, intervalRoot u e c L R z x
  · have hz' : ∃! x, intervalRoot u e c L R (z+B.shift j) x :=
      existsUnique_congr hiff |>.mpr hz
    exact intervalPosition_eq hz' ((hiff _).mpr (intervalPosition_root hz))
  · have hz' : ¬ ∃! x, intervalRoot u e c L R (z+B.shift j) x :=
      fun h => hz ((existsUnique_congr hiff).mp h)
    simp only [intervalPosition,dif_neg hz,dif_neg hz',hlabel]

/-- The single inverse built by root selection has the local IFT graph as
its germ. No equality of chosen local representatives away from the center
is required. -/
theorem intervalPosition_patch_germ {u : Field} {e : Eigen} {c : ℝ}
    {L R φ : Scalar} {z : Point} {x : ℝ}
    (hL : ContinuousAt L z) (hR : ContinuousAt R z)
    (hx : intervalRoot u e c L R z x)
    (hPatch : (Chart.mk u φ e).Patch c (atLong z x))
    (hUnique : ∀ᶠ w in 𝓝 z, ∀ a b, intervalRoot u e c L R w a →
      intervalRoot u e c L R w b → a = b) :
    intervalPosition u e c L R =ᶠ[𝓝 z] φ := by
  have hz := forward_atLong_of_root hx
  have hφ : ContDiffAt ℝ 2 φ z := hz ▸ hPatch.smooth
  have hc := hPatch.center
  rw [hz] at hc
  have he : φ z = x := by
    have hh := congrArg label hc
    change label (atLong z (φ z)) = label (atLong z x) at hh
    simpa only [atLong_label] using hh
  refine intervalPosition_agrees hL hR hφ.continuousAt (he ▸ hx.1) ?_ hUnique
  have hLevel := hPatch.toInverseAt.coordinate
  rw [hz] at hLevel
  exact hLevel


end MHDFourCusp.MHD.PressureRows.Chart
end
#print axioms MHDFourCusp.MHD.PressureRows.Chart.intervalPosition_agrees
