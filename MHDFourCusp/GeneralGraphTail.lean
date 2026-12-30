import MHDFourCusp.GeneralBackground
import MHDFourCusp.TiltedTail

/-!
# Constant exterior states through the local graph continuation
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8700
noncomputable section
namespace MHDFourCusp.MHD.GraphStep.Centered
open Cusp PressureEnergy CartesianEnergy Set
open Divergence (Field SolvesAt dt dx spatial)
open Tail (recenter recenter_smooth recenter_equation)
open scoped ContDiff

variable {K : Set State} {R : ℝ → ℝ} {g : Datum} {U : Field}
  {L D d a r t s : ℝ} {z q p : Point}
variable {u₀ : State}

private theorem speed (h₀ : u₀ ∈ General.zone) :
    FullBoundary.SpeedBound (Cauchy.problem Ω (fun _ _ => u₀))
      metric {u₀} (7/4) := by
  intro j u hu w
  rw [mem_singleton_iff] at hu
  rw [hu,ConeSpeed.fluxForm_eq]
  exact (ConeSpeed.symbol_bound _ h₀.1.1 _).trans
    (mul_le_mul_of_nonneg_right (h₀.2.1 j).le (ConeSpeed.metric_nonneg h₀.1.1 _))

private theorem constant_equation (u₀ : State) (q : Point) :
    Cartesian.equation longitudinal transverse (fun _ => u₀) q := by
  simp [Cartesian.equation]

theorem origin_unique (hz₀ : u₀ ∈ General.zone) (ht : 0 < t) (hd : (7/4)*t < d)
    (hu : ContDiff ℝ ∞ U)
    (he : ∀ q, clock q ∈ Icc 0 t → |axis q| ≤ d →
      U q ∈ Ω ∧ Cartesian.equation longitudinal transverse U q)
    (h₀ : ∀ q, clock q = 0 → |axis q| ≤ d → U q = u₀) :
    U (event t 0) = u₀ := by
  let p := event t 0
  have hp : Cartesian.time 2 p = t := clock_event _ _
  have hy (j : Fin 3) : FullAtlas.Overlap.π j p = 0 := by
    change (event t 0) (some j) = 0
    simp [event,vec,Cartesian.e]
  refine Eq.symm (FullRestart.slab_compare (U := fun _ => u₀) (V := U)
    (l := fun _ => -d) (r := fun _ => d)
    MHD.symmetric (by norm_num : (1:ℝ) ≤ 7/4) (speed hz₀)
    (p := p) (hp.symm ▸ ht) ?_ ?_)
  · intro j
    rw [hp,hy]
    constructor <;> linarith
  · intro y hy
    have hty : clock y ∈ Icc (0:ℝ) t := by rw [← hp]; exact hy.1
    have hy' : -d + 7/4*clock y ≤ axis y ∧ axis y ≤ d - 7/4*clock y := hy.2 0
    have hx : |axis y| ≤ d := abs_le.mpr (by constructor <;> linarith [hty.1])
    have hv := he y hty hx
    exact ⟨mem_singleton _,hz₀.1.1,hv.1,contDiffAt_const,
      hu.contDiffAt.of_le (by simp),constant_equation _ _,hv.2,fun h => (h₀ y h hx).symm⟩

/-- The comparison needs the equation only on the stated box. The
time interval may be traversed forward or backward from a. -/
theorem flat_unique (hz₀ : u₀ ∈ General.zone) (hu : ContDiff ℝ ∞ U) (hd : (7/4)*|clock z - a| < d)
    (he : ∀ y, |clock y - a| ≤ |clock z - a| → |axis y - axis z| ≤ d → SolvesAt U y)
    (h₀ : ∀ y, clock y = a → |axis y - axis z| ≤ d → U y = u₀) :
    U z = u₀ := by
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
  have h : (U ∘ f) p = u₀ := by
    refine origin_unique hz₀ ht hd (hu.comp (recenter_smooth _ _ _)) ?_ ?_
    · intro q hq hq'
      have hy := he (f q)
        (by rw [time,abs_mul,hs,one_mul,abs_of_nonneg hq.1]; exact hq.2)
        (by rwa [space])
      exact ⟨hy.1,recenter_equation (hu.differentiable (by simp) _) hy⟩
    · intro q hq hq'
      exact h₀ (f q) (sub_eq_zero.mp (by rw [time,hq,mul_zero])) (by rwa [space])
  rwa [Function.comp_apply,hf] at h

theorem tail_at (hz₀ : u₀ ∈ General.zone) (h : Solution K r R g U) (hR : ContDiff ℝ ∞ R)
    (hL : ∀ x, L ≤ |x| → deriv R x = 0)
    (hg : ∀ x : Space, D ≤ |x 0| → g x = u₀)
    (ht : |clock z - R (axis z)| < r) (hz : max L D + 7/4*r ≤ |axis z|) :
    U z = u₀ := by
  have hD : D+7/4*r ≤ |axis z| := le_trans
    (add_le_add_right (le_max_right _ _) _) hz
  have hL' : L+7/4*r ≤ |axis z| := le_trans
    (add_le_add_right (le_max_left _ _) _) hz
  have eq {y : Point} (hy : |axis y - axis z| ≤ 7/4*r) :=
    Tail.flat_interval hR hL hL' hy
  refine flat_unique (a := R (axis z)) (d := 7/4*r) hz₀ h.smooth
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
theorem tail (hz₀ : u₀ ∈ General.zone) (h : Solution K r R g U) (hR : ContDiff ℝ ∞ R)
    (hL : ∃ L, ∀ x, L ≤ |x| → deriv R x = 0)
    (hg : ∃ D, ∀ x : Space, D ≤ |x 0| → g x = u₀) :
    ∃ M : ℝ, ∀ z, |clock z - R (axis z)| < r → M < |axis z| → U z = u₀ := by
  obtain ⟨L,hL⟩ := hL
  obtain ⟨D,hg⟩ := hg
  exact ⟨max L D + 7/4*r,fun _ ht hz => tail_at hz₀ h hR hL hg ht hz.le⟩

end MHDFourCusp.MHD.GraphStep.Centered
end
#print axioms MHDFourCusp.MHD.GraphStep.Centered.origin_unique
#print axioms MHDFourCusp.MHD.GraphStep.Centered.flat_unique
#print axioms MHDFourCusp.MHD.GraphStep.Centered.tail_at
#print axioms MHDFourCusp.MHD.GraphStep.Centered.tail
