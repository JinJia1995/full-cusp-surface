import MHDFourCusp.TiltedRestart27Bump
import MHDFourCusp.TiltedVectorGraph
import MHDFourCusp.TiltedChartProfileBound
import MHDFourCusp.TiltedLowerClockScale

/-!
# Physical clock and slope bounds for a shrinking old cut

The support lies in a band of width ε⁸/16 about the comparison endpoints.
The normal derivative costs O(ε⁻⁸), but it only differentiates the time
*increment*. In particular neither the position nor the long entrance
time occurs in the slope bound. The same function raises the roof.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureWord.Top (lowerLapse lowerLapse_derivative lowerLapse_periodic)
open PressureWord.Top.Joint.Fiber (torusProfile torusProfile_smooth torusProfile_jet
  torusProfile_bound torusProfile_periodic)
open scoped ContDiff

variable {ε d s t C W H : ℝ} {f : Space → ℝ} {χ : ℝ → ℝ}

def sideWidth (ε : ℝ) : ℝ := (ε^8/2)/8

/-- A transverse rate on the entire spatial graph, including the parts
where the graph is being cut off. The same budget works for the flat clock. -/
theorem rate_bounds (z : Angles) {p : FullCover.Slope}
    (he : 0 < ε) (small : ε*d ≤ 1/12) (hp : ‖p‖ ≤ d) :
    let g := lowerLapse (torusProfile z d p) ε
    let f := fun x : Space => g (event 0 x)
    ContDiff ℝ ∞ f ∧ HeightPeriods f ∧
    ∀ x, f x ∈ Icc (1/2:ℝ) (3/2) ∧ slopeSize (grad f x) ≤ 2 := by
  intro g f
  have hs : ContDiff ℝ ∞ g := contDiff_const.add
    (contDiff_const.mul (torusProfile_smooth z d p))
  have ef : f = g ∘ Cartesian.spatial 2 := by
    funext x
    simp only [f,event,zero_smul,zero_add,Function.comp_apply]
  refine ⟨by rw [ef]; exact hs.comp (Cartesian.spatial 2).contDiff,?_,?_⟩
  · intro i x
    rw [ef,Function.comp_apply,map_add,map_smul,Cartesian.spatial_single]
    exact lowerLapse_periodic (torusProfile_periodic z d p i) ε _
  · intro x
    have h : |ε*torusProfile z d p (event 0 x)| ≤ 1/2 := by
      rw [abs_mul,abs_of_pos he]
      exact (mul_le_mul_of_nonneg_left (torusProfile_bound z hp _) he.le).trans
        (by linarith only [small])
    refine ⟨⟨by unfold f g lowerLapse; linarith only [(abs_le.mp h).1],
      by unfold f g lowerLapse; linarith only [(abs_le.mp h).2]⟩,?_⟩
    have hgrad (j : Fin 3) : |grad f x j| ≤ 1/2 := by
      have eq : grad f x j = PressureRows.D (Cartesian.e (some j)) g (Cartesian.spatial 2 x) := by
        rw [ef,grad,((hs.differentiable (by simp) _).hasFDerivAt.comp x
          (Cartesian.spatial 2).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
          Cartesian.spatial_single]
        rfl
      rw [eq,lowerLapse_derivative _ _ _ _
        ((torusProfile_smooth z d p).differentiable (by simp) _),abs_mul,abs_of_pos he]
      exact (mul_le_mul_of_nonneg_left
        (torusProfile_jet z hp [some j] (Cartesian.spatial 2 x)) he.le).trans
          (by linarith only [small])
    unfold slopeSize
    exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hgrad j)).trans (by norm_num)

/-- Both graph heights use exactly this function, with d=0 or d=ε⁵⁰. -/
def cutAt (a : ℝ) (χ : ℝ → ℝ) (f : Space → ℝ) (s d : ℝ) :=
  TiltedCutoff.localized a χ (fun x => s*f x+d)

theorem cutAt_apply (a : ℝ) (χ : ℝ → ℝ) (f : Space → ℝ) (s d : ℝ) (x : Space) :
    cutAt a χ f s d x = a+χ (x 0)*(s*f x+d) := rfl

theorem cutAt_smooth (a : ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hf : ContDiff ℝ ∞ f) (s d : ℝ) : ContDiff ℝ ∞ (cutAt a χ f s d) :=
  contDiff_const.add ((hχ.comp TiltedCutoff.axis.contDiff).mul
    ((contDiff_const.mul hf).add contDiff_const))

theorem cutAt_periodic (a : ℝ) (χ : ℝ → ℝ) (hf : HeightPeriods f) (s d : ℝ) :
    HeightPeriods (cutAt a χ f s d) := by
  intro j x
  rw [cutAt_apply,cutAt_apply,hf j]
  simp [Pi.single_apply]

theorem cutAt_slope (a : ℝ) (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hf : ContDiff ℝ ∞ f) (hb : ∀ x, f x ∈ Icc (1/2:ℝ) (3/2) ∧ slopeSize (grad f x) ≤ 2)
    (hd : d ∈ Icc 0 H) (hs : s ∈ Icc 0 (2*H))
    (der : ∀ x, |deriv χ x| ≤ C) (x : Space) :
    slopeSize (grad (cutAt a χ f s d) x) ≤ 4*H + 5*H*C := by
  let r := fun y => s*f y+d
  have hr : DifferentiableAt ℝ r x :=
    (differentiableAt_const _ |>.mul (hf.differentiable (by simp) x)).add_const _
  have eq (j : Fin 3) : grad r x j = s * grad f x j := by
    unfold grad r
    rw [(((hf.differentiable (by simp) x).hasFDerivAt.const_mul s).add_const d).fderiv]
    rfl
  have grad_bnd : slopeSize (grad r x) ≤ 4*H := by
    unfold slopeSize
    simp only [eq,abs_mul,abs_of_nonneg hs.1,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hb x).2 hs.1).trans (by linarith only [hs.2])
  have val : |r x| ≤ 5*H := by
    have h₁ := mul_le_mul_of_nonneg_left (hb x).1.1 hs.1
    have h₂ := mul_le_mul_of_nonneg_left (hb x).1.2 hs.1
    unfold r
    refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [h₁,h₂,hs.1,hs.2,hd.1,hd.2]
  exact (localized_slope a χ r x (hχ.differentiable (by simp) _) hr
    (hχ' _).1 (hχ' _).2).trans (add_le_add grad_bnd
      (mul_le_mul val (der _) (abs_nonneg _) (by linarith only [hd.1,hd.2])))

/-- A common support and slope choice for every centre, reference
length, admissible rate and start time, after fixing the amplitude. -/
theorem crop_threshold :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ c a : ℝ, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, |x-c| ≤ a → χ x = 1) ∧
      (∀ x, a+sideWidth ε/4 ≤ |x-c| → χ x = 0) ∧
      ∀ (t₀ : ℝ) (f : Space → ℝ), ContDiff ℝ ∞ f →
        (∀ x, f x ∈ Icc (1/2:ℝ) (3/2) ∧ slopeSize (grad f x) ≤ 2) →
        ∀ s ∈ Icc 0 (2*ε^50), ∀ d ∈ Icc 0 (ε^50), ∀ x,
          slopeSize (grad (cutAt t₀ χ f s d) x) ≤ 9/16 := by
  obtain ⟨C,_,cut⟩ := TiltedCutoff.shrinking_cutoff
  have small : ∀ᶠ ε : ℝ in 𝓝 0, 4*ε^50 + 80*C*ε^42 < 9/16 :=
    (show ContinuousAt (fun ε : ℝ => 4*ε^50 + 80*C*ε^42) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with ε he bound
  change 0 < ε at he
  have hW : 0 < sideWidth ε := by unfold sideWidth; positivity
  intro c a
  obtain ⟨χ,hχ,hsize,one,zero,der⟩ := cut c a (sideWidth ε) hW
  refine ⟨χ,hχ,hsize,one,zero,?_⟩
  intro t₀ f hf hb s hs d hd x
  have fee : 5*ε^50*(C/sideWidth ε) = 80*C*ε^42 := by
    unfold sideWidth
    field_simp
    ring
  exact (cutAt_slope t₀ hχ hsize hf hb hd hs der x).trans
    (by rw [fee]; exact bound.le)

end MHDFourCusp.MHD.GraphVector.FixedWall
end
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.rate_bounds
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.crop_threshold
