import MHDFourCusp.GraphCurrent
import FullCuspShear

/-! Put the amplitude into a stationary scalar component, so all
exterior cut-off data solve one fixed symmetric-hyperbolic system.
The decoded physical state is rest + a F.  The local scalar a is
constant on the physical slab, but may be cut off outside it. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CollarScaled
open Cusp FullShear Set Filter Topology InnerProductSpace
open scoped ContDiff InnerProductSpace
abbrev Aux := Aug.State State ℝ

def decode (z : Aux) : State := rest + Aug.passive z • Aug.physical z
def domain : Set Aux := decode ⁻¹' Ω
def block (A : State → State →L[ℝ] State) (z : Aux) : Aux →L[ℝ] Aux :=
  Aug.lift.comp ((A (decode z)).comp Aug.physical)
def longitudinal := block MHD.longitudinal
def transverse (j : Fin 2) := block (MHD.transverse j)
def metric (z : Aux) : LocalEnergy.Form Aux :=
  (MHD.metric (decode z)).bilinearComp Aug.physical Aug.physical +
    (innerSL ℝ : LocalEnergy.Form ℝ).bilinearComp Aug.passive Aug.passive

theorem decode_smooth : ContDiff ℝ ∞ decode :=
  contDiff_const.add ((Aug.passive (E := State) (W := ℝ)).contDiff.smul (Aug.physical (E := State) (W := ℝ)).contDiff)

@[simp] theorem block_phys (A : State → State →L[ℝ] State) (z v : Aux) :
    Aug.physical (block A z v) = A (decode z) (Aug.physical v) := by simp [block]
@[simp] theorem block_pass (A : State → State →L[ℝ] State) (z v : Aux) :
    Aug.passive (block A z v) = 0 := by simp [block]

theorem metric_apply (z v w : Aux) :
    metric z v w =
      MHD.metric (decode z) (Aug.physical v) (Aug.physical w) +
      ⟪Aug.passive v, Aug.passive w⟫_ℝ := rfl

theorem metric_smooth {z : Aux} (hz : z ∈ domain) : ContDiffAt ℝ 1 metric z := by
  let R := (ContinuousLinearMap.compL ℝ Aux State ℝ).flip (Aug.physical (E := State) (W := ℝ))
  have h := ((MHD.metric_smooth hz).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).comp z (decode_smooth.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt
  have h' := h.clm_comp (contDiffAt_const (c := Aug.physical (E := State) (W := ℝ)))
  exact ((contDiffAt_const (c := R)).clm_comp h').add contDiffAt_const

theorem block_smooth {A : State → State →L[ℝ] State} {z : Aux}
    (h : ContDiffAt ℝ ∞ A (decode z)) : ContDiffAt ℝ ∞ (block A) z :=
  contDiffAt_const.clm_comp ((h.comp z decode_smooth.contDiffAt).clm_comp contDiffAt_const)

theorem symmetric : Branch.Symmetric longitudinal transverse metric domain where
  domain := domain_open.preimage decode_smooth.continuous
  metric _ h := metric_smooth h
  positive z hz v hv := by
    rw [metric_apply]
    by_cases h : Aug.physical v = 0
    · have hp : Aug.passive v ≠ 0 := fun hp => hv ((Aug.state_zero_iff v).mpr ⟨h,hp⟩)
      simpa [h] using real_inner_self_pos.mpr hp
    exact add_pos_of_pos_of_nonneg (MHD.metric_pos hz _ h) real_inner_self_nonneg
  symmetry z hz v w := by
    rw [metric_apply,metric_apply,MHD.metric_comm,real_inner_comm (Aug.passive v)]
  longitudinal z hz := block_smooth (MHD.symmetric.longitudinal _ hz)
  transverse j z hz := block_smooth (MHD.symmetric.transverse j _ hz)
  adjA z hz v w := by
    change metric z (block MHD.longitudinal z v) w = metric z v (block MHD.longitudinal z w)
    simp only [metric_apply,block_phys,block_pass,inner_zero_left,inner_zero_right,add_zero]
    exact MHD.symmetric.adjA _ hz _ _
  adjD j z hz v w := by
    change metric z (block (MHD.transverse j) z v) w = metric z v (block (MHD.transverse j) z w)
    simp only [metric_apply,block_phys,block_pass,inner_zero_left,inner_zero_right,add_zero]
    exact MHD.symmetric.adjD j _ hz _ _

theorem row_iff (z v : Aux) (q : Fin 3 → Aux) :
    v + longitudinal z (q 0) + (∑ j, transverse j z (q j.succ)) = 0 ↔
    Aug.physical v + MHD.longitudinal (decode z) (Aug.physical (q 0)) +
      (∑ j, MHD.transverse j (decode z) (Aug.physical (q j.succ))) = 0 ∧ Aug.passive v = 0 := by
  rw [Aug.state_zero_iff]
  simp [longitudinal,transverse,map_add,map_sum]

/-- On the region where the passive scalar is constant, decoding
gives exactly the original physical MHD solution. -/
theorem decode_solves {F : Divergence.Point → Aux} {z : Divergence.Point} {a : ℝ}
    (hf : DifferentiableAt ℝ F z) (hz : F z ∈ domain)
    (ha : Aug.passive ∘ F =ᶠ[𝓝 z] fun _ => a)
    (he : Cartesian.equation longitudinal transverse F z) :
    Divergence.SolvesAt (decode ∘ F) z := by
  have h := (row_iff (F z) (fderiv ℝ F z Divergence.dt)
    (fun j => fderiv ℝ F z (Divergence.dx j))).mp he
  have hp := (Aug.physical (E := State) (W := ℝ)).hasFDerivAt.comp z hf.hasFDerivAt
  have hd : decode ∘ F =ᶠ[𝓝 z] fun y => rest + a • Aug.physical (F y) := by
    filter_upwards [ha] with y hy
    change Aug.passive (F y) = a at hy
    simp [decode,hy]
  have hder (v : Divergence.Point) :
      fderiv ℝ (decode ∘ F) z v = a • Aug.physical (fderiv ℝ F z v) := by
    rw [hd.fderiv_eq]
    exact DFunLike.congr_fun (((hp.const_smul a).const_add rest).fderiv) v
  refine ⟨hz,?_⟩
  rw [residual_split]
  simp only [Divergence.spatial,hder,Function.comp_apply,map_smul,← Finset.smul_sum,← smul_add]
  simpa only [smul_zero] using congrArg (a • ·) h.1

open PressureEnergy (event vec)
open CartesianEnergy (clock)

/-- The auxiliary scalar retains its initial value on each vertical
line; this does not require the scalar to be constant off the slab. -/
theorem passive_stationary {F : Divergence.Point → Aux} {s r : ℝ} (hr : 0 < r)
    (hf : ContDiff ℝ ∞ F)
    (he : ∀ z, |clock z-s| < r → Cartesian.equation longitudinal transverse F z)
    (z : Divergence.Point) (hz : |clock z-s| < r) :
    Aug.passive (F z) = Aug.passive (F (event s (Cartesian.spaceProj 2 z))) := by
  let x := Cartesian.spaceProj 2 z
  let H := fun t => Aug.passive (F (event t x))
  have hp : ContDiff ℝ ∞ (Aug.passive ∘ F) := Aug.passive.contDiff.comp hf
  have hd (t : ℝ) (ht : t ∈ Ioo (s-r) (s+r)) : HasDerivAt H 0 t := by
    have line : HasDerivAt (fun y => event y x) Divergence.dt t := by
      simpa only [one_smul] using
        ((hasDerivAt_id' t).smul_const (vec .t)).add_const (Cartesian.spatial 2 x)
    have ht' : |clock (event t x)-s| < r := by
      rw [CartesianEnergy.clock_event,abs_lt]
      exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    have hh := (row_iff (F (event t x)) (fderiv ℝ F (event t x) Divergence.dt)
      (fun j => fderiv ℝ F (event t x) (Divergence.dx j))).mp (he _ ht')
    have d := ((Aug.passive (E := State) (W := ℝ)).hasFDerivAt.comp _ (hf.differentiable (by simp) (event t x)).hasFDerivAt).comp_hasDerivAt t line
    simpa only [ContinuousLinearMap.comp_apply,hh.2] using d
  have ht : clock z ∈ Ioo (s-r) (s+r) := by
    have h := abs_lt.mp hz
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have b := (convex_Ioo (s-r) (s+r)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt)
    (C := 0) (fun t ht => by rw [(hd t ht).deriv,norm_zero])
    (show s ∈ Ioo (s-r) (s+r) from ⟨by linarith,by linarith⟩) ht
  rw [zero_mul] at b
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm b (norm_nonneg _)))
  change Aug.passive (F (event (clock z) x)) = Aug.passive (F (event s x)) at eq
  have hpt : event (clock z) x = z := by
    funext j
    cases j <;> simp [x,event,vec,Cartesian.e,clock,Cartesian.spaceProj]
  rwa [hpt] at eq

end MHDFourCusp.MHD.CollarScaled
end

#print axioms MHDFourCusp.MHD.CollarScaled.symmetric
#print axioms MHDFourCusp.MHD.CollarScaled.row_iff

#print axioms MHDFourCusp.MHD.CollarScaled.decode_solves

#print axioms MHDFourCusp.MHD.CollarScaled.passive_stationary
