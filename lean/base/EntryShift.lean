import ChartData
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Comparison at two physical positions with a common label

Follow the straight segment from the reference position to the actual
position on one longitudinal fiber. Its tangent is the signed position
difference times the longitudinal direction. Only derivatives of the
reference field are needed along this segment.
-/
namespace Cusp.FromGraph
open Set Chain
open scoped ContDiff
noncomputable section

variable {κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {a : κ} {l : D →L[ℝ] ℝ} {Φ Ψ : D → ℝ} {x : D}

def fiberPoint (e : κ → D) (a : κ) (l : D →L[ℝ] ℝ) (Φ Ψ : D → ℝ) (x : D) (s : ℝ) :=
  graphMap e a l Ψ x + s • ((Φ x - Ψ x) • e a)

theorem fiber_zero :
    fiberPoint e a l Φ Ψ x 0 = graphMap e a l Ψ x := by
  rw [fiberPoint,zero_smul,add_zero]

theorem fiber_one :
    fiberPoint e a l Φ Ψ x 1 = graphMap e a l Φ x := by
  have h : Ψ x - l x + (Φ x - Ψ x) = Φ x - l x := by abel
  simp only [fiberPoint,graphMap,one_smul,add_assoc,← add_smul,h]

theorem fiber_rate {w : D → E} (hw : ContDiff ℝ ∞ w) (s : ℝ) :
    HasDerivAt (fun r => w (fiberPoint e a l Φ Ψ x r))
      ((Φ x - Ψ x) • mixed e [a] w (fiberPoint e a l Φ Ψ x s)) s := by
  have hd : HasDerivAt (fiberPoint e a l Φ Ψ x) ((Φ x - Ψ x) • e a) s := by
    simpa only [fiberPoint,one_smul] using
      ((hasDerivAt_id' s).smul_const ((Φ x - Ψ x) • e a)).const_add (graphMap e a l Ψ x)
  have h := ((contDiff_infty_iff_fderiv.mp hw).1 _).hasFDerivAt.comp_hasDerivAt s hd
  rw [map_smul] at h
  exact h

/-- A positive derivative of the reference label controls the inverse
displacement by the state error evaluated at the actual position. -/
theorem entry_shift {u v : D → E} {U₀ : E} {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    (hv : ContDiff ℝ ∞ v) (hc : 0 < c)
    (label : ℓ (u (graphMap e a l Φ x) - U₀) = ℓ (v (graphMap e a l Ψ x) - U₀))
    (slope : ∀ s ∈ Icc (0:ℝ) 1, c ≤ ℓ (mixed e [a] v (fiberPoint e a l Φ Ψ x s))) :
    |Φ x - Ψ x| ≤ (‖ℓ‖/c) * ‖u (graphMap e a l Φ x) - v (graphMap e a l Φ x)‖ := by
  let p := fun s => ℓ (v (fiberPoint e a l Φ Ψ x s))
  let g := fun s => (Φ x - Ψ x) * ℓ (mixed e [a] v (fiberPoint e a l Φ Ψ x s))
  have rate (s : ℝ) : HasDerivAt p (g s) s := by
    have h := ℓ.hasFDerivAt.comp_hasDerivAt s
      (fiber_rate (e := e) (a := a) (l := l) (Φ := Φ) (Ψ := Ψ) (x := x) hv s)
    rw [map_smul,smul_eq_mul] at h
    exact h
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope p g zero_lt_one
    (HasDerivAt.continuousOn (fun z _ => rate z)) (fun z _ => rate z)
  have h := slope s (Ioo_subset_Icc_self hs)
  rw [map_sub,map_sub,sub_left_inj] at label
  unfold p g at eq
  rw [sub_zero,div_one,fiber_one,fiber_zero,← label,← map_sub] at eq
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg (Φ x - Ψ x))).trans ?_
  rw [← abs_of_pos (hc.trans_le h),← abs_mul,eq,← Real.norm_eq_abs]
  exact ℓ.le_opNorm _

/-- Use a reference derivative to compare the same physical expression
at the two positions. This applies to a spatial derivative of any order. -/
theorem entry_transport {w : D → E} {L : ℝ} (hw : ContDiff ℝ ∞ w)
    (bound : ∀ s ∈ Icc (0:ℝ) 1, ‖mixed e [a] w (fiberPoint e a l Φ Ψ x s)‖ ≤ L) :
    ‖w (graphMap e a l Φ x) - w (graphMap e a l Ψ x)‖ ≤ L * |Φ x - Ψ x| := by
  have h : ‖w (fiberPoint e a l Φ Ψ x 1) - w (fiberPoint e a l Φ Ψ x 0)‖ ≤
      L * |Φ x - Ψ x| := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s => w (fiberPoint e a l Φ Ψ x s))
      (f' := fun s => (Φ x - Ψ x) • mixed e [a] w (fiberPoint e a l Φ Ψ x s))
      (fun s _ => (fiber_rate hw s).hasDerivWithinAt) ?_
    intro s hs
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (bound s (Ico_subset_Icc_self hs)) (abs_nonneg _)
  rw [fiber_one,fiber_zero] at h
  exact h

end
end Cusp.FromGraph
