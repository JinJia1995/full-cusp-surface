import MHDFourCusp.TiltedRestart
import FullCuspLocalBox

/-!
# Constant tails persist on both sides of a graph restart

We use the physical comparison theorem with the constant rest field
as its first solution. Only that solution enters the speed estimate.
A cone with coordinate speed 7/4 therefore suffices even when no
uniform speed bound on the restarted solution has been specified.

An affine change of all four coordinates identifies either side of a
flat piece of the graph with positive time. Reversing space together
with time preserves the physical equation.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphStep
open Cusp PressureEnergy CartesianEnergy Set
open Divergence (Field SolvesAt dt dx spatial)
open scoped ContDiff

variable {K : Set State} {R : ℝ → ℝ} {g : Datum} {U : Field}
  {L D d a r t s : ℝ} {z q p : Point}

namespace Tail

def recenter (z p : Point) (s : ℝ) (q : Point) : Point := z + s • (q-p)

theorem recenter_smooth (z p : Point) (s : ℝ) : ContDiff ℝ ∞ (recenter z p s) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul s)

theorem recenter_equation (hu : DifferentiableAt ℝ U (recenter z p s q))
    (he : SolvesAt U (recenter z p s q)) :
    Cartesian.equation longitudinal transverse (U ∘ recenter z p s) q := by
  have hd : HasFDerivAt (recenter z p s) (s • ContinuousLinearMap.id ℝ Point) q :=
    (((hasFDerivAt_id q).sub_const p).const_smul s).const_add z
  have hf := (hu.hasFDerivAt.comp q hd).fderiv
  have hr := he.2
  rw [residual_split] at hr
  simp only [Cartesian.equation,hf,Function.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,
    ← Finset.smul_sum,← smul_add]
  exact (congrArg (fun w => s • w) hr).trans (smul_zero s)

private theorem rest_speed :
    FullBoundary.SpeedBound (Cauchy.problem Ω (fun _ _ => rest))
      metric {rest} (7/4) := by
  intro j u hu w
  rw [mem_singleton_iff] at hu
  rw [hu,ConeSpeed.fluxForm_eq]
  exact ConeSpeed.rest_bound _ _

private theorem rest_equation (q : Point) :
    Cartesian.equation longitudinal transverse (fun _ => rest) q := by
  simp [Cartesian.equation]

theorem origin_unique (ht : 0 < t) (hd : (7/4)*t < d)
    (hu : ContDiff ℝ ∞ U)
    (he : ∀ q, clock q ∈ Icc 0 t → |axis q| ≤ d →
      U q ∈ Ω ∧ Cartesian.equation longitudinal transverse U q)
    (h₀ : ∀ q, clock q = 0 → |axis q| ≤ d → U q = rest) :
    U (event t 0) = rest := by
  let p := event t 0
  have hp : Cartesian.time 2 p = t := clock_event _ _
  have hy (j : Fin 3) : FullAtlas.Overlap.π j p = 0 := by
    change (event t 0) (some j) = 0
    simp [event,vec,Cartesian.e]
  refine Eq.symm (FullRestart.slab_compare (U := fun _ => rest) (V := U)
    (l := fun _ => -d) (r := fun _ => d)
    MHD.symmetric (by norm_num : (1:ℝ) ≤ 7/4) rest_speed
    (p := p) (hp.symm ▸ ht) ?_ ?_)
  · intro j
    rw [hp,hy]
    constructor <;> linarith
  · intro y hy
    have hty : clock y ∈ Icc (0:ℝ) t := by rw [← hp]; exact hy.1
    have hy' : -d + 7/4*clock y ≤ axis y ∧ axis y ≤ d - 7/4*clock y := hy.2 0
    have hx : |axis y| ≤ d := abs_le.mpr (by constructor <;> linarith [hty.1])
    have hv := he y hty hx
    exact ⟨mem_singleton _,rest_oblique.1,hv.1,contDiffAt_const,
      hu.contDiffAt.of_le (by simp),rest_equation _,hv.2,fun h => (h₀ y h hx).symm⟩

/-- The comparison needs the equation only on the stated box. The
time interval may be traversed forward or backward from a. -/
theorem flat_unique (hu : ContDiff ℝ ∞ U) (hd : (7/4)*|clock z - a| < d)
    (he : ∀ y, |clock y - a| ≤ |clock z - a| → |axis y - axis z| ≤ d → SolvesAt U y)
    (h₀ : ∀ y, clock y = a → |axis y - axis z| ≤ d → U y = rest) :
    U z = rest := by
  by_cases hz : clock z = a
  · apply h₀ _ hz
    simpa [hz] using hd.le
  let t := |clock z - a|
  have ht : 0 < t := abs_pos.mpr (sub_ne_zero.mpr hz)
  obtain ⟨s,hs,heq⟩ : ∃ s : ℝ, |s| = 1 ∧ s*t = clock z - a := by
    rcases le_total 0 (clock z-a) with h|h
    · exact ⟨1,abs_one,by simp [t,abs_of_nonneg h]⟩
    · exact ⟨-1,by simp,by simp [t,abs_of_nonpos h]⟩
  let p := event t 0
  let f := recenter z p s
  have hf : f p = z := by simp [f,recenter]
  have time (q) : clock (f q) - a = s * clock q := by
    simp only [f,recenter,p,map_add,map_smul,map_sub,clock_event,smul_eq_mul]
    linarith
  have space (q) : |axis (f q) - axis z| = |axis q| := by
    simp only [f,recenter,p,map_add,map_smul,map_sub,axis_event,smul_eq_mul,
      Pi.zero_apply,sub_zero,add_sub_cancel_left,abs_mul,hs,one_mul]
  have h : (U ∘ f) p = rest := by
    refine origin_unique ht hd (hu.comp (recenter_smooth _ _ _)) ?_ ?_
    · intro q hq hq'
      have hy := he (f q)
        (by rw [time,abs_mul,hs,one_mul,abs_of_nonneg hq.1]; exact hq.2)
        (by rwa [space])
      exact ⟨hy.1,recenter_equation (hu.differentiable (by simp) _) hy⟩
    · intro q hq hq'
      exact h₀ (f q) (sub_eq_zero.mp (by rw [time,hq,mul_zero])) (by rwa [space])
  rwa [Function.comp_apply,hf] at h

theorem flat_interval (hR : ContDiff ℝ ∞ R) (hL : ∀ x, L ≤ |x| → deriv R x = 0)
    {x y : ℝ} (hx : L+d ≤ |x|) (hy : |y-x| ≤ d) : R y = R x := by
  have hd := (abs_nonneg _).trans hy
  have right : y ∈ Icc (x-d) (x+d) := by
    rw [abs_le] at hy
    constructor <;> linarith
  have left : x ∈ Icc (x-d) (x+d) := ⟨by linarith,by linarith⟩
  have hf (q) (hq : q ∈ Icc (x-d) (x+d)) : ‖deriv R q‖ ≤ 0 := by
    have hc : |x-q| ≤ d := abs_le.mpr (by constructor <;> linarith [hq.1,hq.2])
    have hl : L ≤ |q| := by linarith [abs_sub_abs_le_abs_sub x q]
    rw [hL _ hl,norm_zero]
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun q _ => hR.differentiable (by simp) q) hf left right
  rw [zero_mul] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

end Tail

/-- An explicit uniform tail radius. The bound uses only the flatness
thresholds and the restart time radius. -/
theorem Solution.tail_at (h : Solution K r R g U) (hR : ContDiff ℝ ∞ R)
    (hL : ∀ x, L ≤ |x| → deriv R x = 0)
    (hg : ∀ x : Space, D ≤ |x 0| → g x = rest)
    (ht : |clock z - R (axis z)| < r) (hz : max L D + 7/4*r ≤ |axis z|) :
    U z = rest := by
  have hD : D+7/4*r ≤ |axis z| := le_trans
    (add_le_add_right (le_max_right _ _) _) hz
  have hL' : L+7/4*r ≤ |axis z| := le_trans
    (add_le_add_right (le_max_left _ _) _) hz
  have eq {y : Point} (hy : |axis y - axis z| ≤ 7/4*r) :=
    Tail.flat_interval hR hL hL' hy
  refine Tail.flat_unique (a := R (axis z)) (d := 7/4*r) h.smooth
    (mul_lt_mul_of_pos_left ht (by norm_num)) ?_ ?_
  · intro y hty hy
    apply h.equation
    rw [eq hy]
    exact hty.trans_lt ht
  · intro y hty hy
    have hd : D ≤ |axis y| := by
      rw [abs_sub_comm] at hy
      linarith [abs_sub_abs_le_abs_sub (axis z) (axis y)]
    have hh := h.trace (Cartesian.spaceProj 2 y)
    change U (event (R (axis y)) (Cartesian.spaceProj 2 y)) = _ at hh
    rw [eq hy,← hty,event_of_point] at hh
    exact hh.trans (hg _ hd)

/-- The region is open in the graph clock and contains both sides of
the restarting graph. -/
theorem Solution.tail (h : Solution K r R g U) (hR : ContDiff ℝ ∞ R)
    (hL : ∃ L, ∀ x, L ≤ |x| → deriv R x = 0)
    (hg : ∃ D, ∀ x : Space, D ≤ |x 0| → g x = rest) :
    ∃ M : ℝ, ∀ z, |clock z - R (axis z)| < r → M < |axis z| → U z = rest := by
  obtain ⟨L,hL⟩ := hL
  obtain ⟨D,hg⟩ := hg
  exact ⟨max L D + 7/4*r,fun _ ht hz => h.tail_at hR hL hg ht hz.le⟩

end MHDFourCusp.MHD.GraphStep

