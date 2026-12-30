import MHDFourCusp.PressureResidueFullScale

/-!
# The full Cartesian residue at a pressure zero

The covector in the limit takes the longitudinal component of an
increment and subtracts the displacement of the pressure graph.
Multiplying that scalar by the longitudinal residue gives the
limiting differential in every direction. In particular the limit
is nonzero and has one-dimensional image.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set Filter Topology
open PressureRows (Chart D db dy)
open PressureEnergy (Space event)
open scoped ContDiff

variable {q : Chart} {z : Space} {a T : ℝ} {w v : Q}

open Divergence (dt)

structure FullResidue (q : Chart) (z : Space) (T : ℝ) (w v : Q) : Prop
    extends Residue q z T w v,
      ColumnLimits q z T (fun t => T-t)
        ((-q.e.speed (w.1,w.2.1.2)) • pole q w v) (pole q w v)
        (fun j => (-w.2.1.2 j) • pole q w v)

theorem full_residue (ha : a < T) (hs : ∀ t ∈ Ico a T, Smooth q (event t z))
    (hw : Tendsto (path q [] z) (𝓝[<] T) (𝓝 w))
    (hv : Tendsto (path q [none] z) (𝓝[<] T) (𝓝 v))
    (hj : w.2.1.1 = 0) (hd : v.2.1.1 < 0) (he : (symbols q.e).RegularAt w) :
    FullResidue q z T w v := by
  have hh := residue ha hs hw hv hj hd he.R.continuousAt
  have h₀ : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds).const_sub T
  have ht := trace_columns (b := pole q w v) ha hs hw hv he h₀ hh.physical
  have hg : graphSpeed q w = q.e.speed (w.1,w.2.1.2) := by
    rw [graphSpeed,hj,zero_mul,sub_zero]
  exact ⟨hh,by simpa only [hg,zero_smul,zero_sub,neg_smul] using ht⟩

theorem full_residue_on_range {K W : Set Q} (hr : NormalRows.Region (symbols q.e) K W)
    (ha : a < T) (hs : ∀ t ∈ Ico a T, Smooth q (event t z))
    (hk : ∀ t ∈ Ico a T, state q (event t z) ∈ K)
    (hw : Tendsto (path q [] z) (𝓝[<] T) (𝓝 w))
    (hv : Tendsto (path q [none] z) (𝓝[<] T) (𝓝 v))
    (hj : w.2.1.1 = 0) (hd : v.2.1.1 < 0) :
    FullResidue q z T w v := by
  have hm : w ∈ K := hr.compact.isClosed.mem_of_tendsto hw
    (eventually_of_mem (Ico_mem_nhdsLT ha) hk)
  exact full_residue ha hs hw hv hj hd (hr.smooth w (hr.inside hm))

namespace FullResidue
variable (h : FullResidue q z T w v)
include h

theorem matrix :
    Tendsto (fun t => (T-t) • fderiv ℝ q.u (q.graph (event t z))) (𝓝[<] T)
      (𝓝 (poleMatrix q w v)) := by
  rw [← poleMatrix_eq]
  exact h.toColumnLimits.matrix

theorem action (x : Point) :
    Tendsto (fun t => (T-t) • fderiv ℝ q.u (q.graph (event t z)) x)
      (𝓝[<] T) (𝓝 (conormal q w x • pole q w v)) :=
  (ContinuousLinearMap.apply ℝ State x).continuous.continuousAt.tendsto.comp h.matrix

theorem matrix_nonzero : poleMatrix q w v ≠ 0 := by
  intro hz
  have he := DFunLike.congr_fun hz db
  rw [poleMatrix,ContinuousLinearMap.smulRight_apply,conormal_db,one_smul] at he
  exact h.nonzero he

theorem matrix_diverges :
    Tendsto (fun t => ‖fderiv ℝ q.u (q.graph (event t z))‖) (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro B
  have ht : Tendsto (fun t => (T-t)*B) (𝓝[<] T) (𝓝 0) := by
    simpa using (show Tendsto (fun t => T-t) (𝓝[<] T) (𝓝 (T-T)) from
      tendsto_const_nhds.sub nhdsWithin_le_nhds).mul_const B
  have hb := ht.eventually_lt h.matrix.norm (norm_pos_iff.mpr h.matrix_nonzero)
  filter_upwards [hb,self_mem_nhdsWithin] with t h₁ h₂
  have hp : 0 < T-t := sub_pos.mpr h₂
  have heq : ‖(T-t) • fderiv ℝ q.u (q.graph (event t z))‖ =
      (T-t) * ‖fderiv ℝ q.u (q.graph (event t z))‖ := by
    simpa only [Real.norm_eq_abs,abs_of_pos hp] using
      norm_smul (T-t) (fderiv ℝ q.u (q.graph (event t z)))
  rw [heq] at h₁
  exact (lt_of_mul_lt_mul_left h₁ hp.le).le

end FullResidue

end MHDFourCusp.MHD.PressureWord.Sobolev
end
