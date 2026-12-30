import MHDFourCusp.GeneralEntranceCompression

/-!
# A uniform error of order ε² in the physical compression rate
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryRate) "Σ₁" => Sample c i B J N k n

theorem rate_terms (c : PlaneBounds) (i : Family) (B : ℝ) (hk : 2 ≤ k)
    (hN : 1 ≤ N) (hn : 3 ≤ n) (hJ : 1 < J) :
    ∃ C ≥ (0:ℝ), ∀ s : Sample c i B J N k n,
      |fderiv ℝ (eigenvalue i) (s.baseAt s.target)
        (step normalIndex s.baseAt s.target - s.principalScale • s.oldFlat s.target) -
        step normalIndex s.slip s.target| ≤ C*s.ε^2 := by
  have a := derivative_error (c := c) (i := i) (B := B) (j := 0)
    (by omega : 0+1 ≤ k) (by omega : 0 ≤ N) hn hJ hk
  have b := slip_words (c := c) (i := i) (B := B) hk hN hn hJ hk
  obtain ⟨A,_,ha⟩ := physical_value (f := fun (s : Sample c i B J N k n) y =>
    step normalIndex s.baseAt y - s.principalScale • s.oldFlat y)
    (fun s => pow_pos s.pos 2) a
  obtain ⟨D,hD,hd⟩ := physical_scale (f := slip) (fun s => pow_pos s.pos 2) b
  obtain ⟨L,hL⟩ := c.compact.exists_bound_of_continuousOn (f := fderiv ℝ (eigenvalue i))
    (fun u hu => ((eigenvalue_smooth i (c.zone hu).1).fderiv_right (m := ∞)
      (by simp)).continuousAt.continuousWithinAt)
  refine ⟨max 0 (L*A+D),le_max_left _ _,fun s => ?_⟩
  have h₁ := hL _ s.baseAt_mem
  have h₂ : |step normalIndex s.slip s.target| ≤ D*s.ε^2 := by
    rw [← Real.norm_eq_abs]
    exact hd s [normalIndex] le_rfl
  have hh := mul_le_mul h₁ (ha s) (norm_nonneg _) ((norm_nonneg _).trans h₁)
  rw [← Real.norm_eq_abs] at h₂ ⊢
  apply (norm_sub_le _ _).trans
  refine (add_le_add (((fderiv ℝ (eigenvalue i) _).le_opNorm _).trans hh) h₂).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem rate_coefficient (i : Family) (B J : ℝ) (hB : 0 ≤ B) (hJ : 1 < J) :
    ∃ L ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ b ∈ fields, ∀ u : State,
      ‖u-background b‖ ≤ B*ε → |gauge i b| ≤ J →
      |ε*gauge i b*(waveRate i u - waveRate i (background b))| ≤ L*ε^2 := by
  obtain ⟨r,hr,hk,hv,hz,ball⟩ := convex_tube
  obtain ⟨C,hC,_,_,lip⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (smooth_cost hk hv (fun _ h => (hz h).1) (waveRate_smooth i))).exists
  have hj := zero_lt_one.trans hJ
  refine ⟨J*C*B,by positivity,?_⟩
  filter_upwards [eventually_small B hr,self_mem_nhdsWithin] with ε he hp
  change 0 < ε at hp
  intro b hb u hu hg
  have h := lip u (ball b hb (Metric.mem_closedBall.mpr
    (by rw [dist_eq_norm]; exact hu.trans he))) _
    (ball b hb (Metric.mem_closedBall_self hr.le))
  rw [Real.norm_eq_abs] at h
  rw [abs_mul,abs_mul,abs_of_pos hp]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hg hp.le)
    (h.trans (mul_le_mul_of_nonneg_left hu hC)) (abs_nonneg _) (by positivity)).trans_eq
  ring

theorem uniform_rate (c : PlaneBounds) (i : Family) (hB : 0 < B) (hJ : 1 < J)
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hn : 3 ≤ n) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      |step none s.thickness s.target + ε*i.k| ≤ C*ε^2 := by
  obtain ⟨A,hA,ha⟩ := rate_terms c i B hk hN hn hJ
  obtain ⟨D,hD,hd⟩ := rate_coefficient i B J hB.le hJ
  refine ⟨A+D,add_nonneg hA hD,?_⟩
  filter_upwards [hd] with ε bound
  rintro s rfl
  have h : ‖s.baseAt s.target - background s.b‖ ≤ B*s.ε := by
    rw [baseAt,Function.comp_apply,s.return_at,basic,s.proj]
    exact s.close
  rw [s.compression_identity hk hN hn hJ,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha s)
    (bound _ s.ready.inlet.hb _ h s.ready.inlet.cost.width))

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.rate_terms
#print axioms MHDFourCusp.MHD.General.Entry.Sample.rate_coefficient
#print axioms MHDFourCusp.MHD.General.Entry.Sample.uniform_rate
