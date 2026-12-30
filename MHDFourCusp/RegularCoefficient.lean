import MHDFourCusp.RegularGradient

/-!
# The plane estimate on nested entrance graphs

The same envelope works on both graphs. The logarithmic bound
is for a continuous majorant, so there is no measurability
hypothesis about suprema over changing horizontal sections.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.RegularCost
open MHD PlaneRays PlaneFlow Regional Set Filter Topology MeasureTheory
open scoped ContDiff

variable {D r ε B h m : ℝ} {U : PlaneRays.Profile}
  {T : ℝ → ℝ} {A C τ a x : Family → ℝ} {i : Family} {z : PlaneFlow.Point}

theorem time_range (g : Ready ε 1 D r C T U τ a x) (i : Family) :
    0 ≤ τ i ∧ τ i ≤ horizon/ε := by
  rw [← g.tops.contact i]
  exact ⟨(g.tops.positive _).le,(g.tops.horizon_bound _).le⟩

theorem floor (g : Ready ε 1 D r C T U τ a x) (y : ℝ) :
    Family.rightFast.τ/2/ε ≤ T y := by
  obtain ⟨w,R,θ,S,_,hg,_,hT,hs⟩ := g.formation.geometry
  have h : Plateaus ε 1 w R T θ τ S := ⟨hT,hs⟩
  exact (hg.1.bounds y).1.trans (((h.stage .rightFast).lower y).trans (h.le _ y))

structure EntranceGraph (ε h : ℝ) (T : ℝ → ℝ) (τ x : Family → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (lowered T h)
  slope : Slope (lowered T h)
  lower : ∀ y, Family.rightFast.τ/4/ε ≤ lowered T h y
  upper : ∀ y, lowered T h y < horizon/ε
  inside : ∀ y, lowered T h y < T y
  plateau : ∀ i, ∀ᶠ y in 𝓝 (x i), lowered T h y = τ i - h

theorem entrance (g : Ready ε 1 D r C T U τ a x) (he : ε ≤ 1)
    (hs : ε ≤ Family.rightFast.τ/4) (hh : h ∈ Icc (ε^50/2) (ε^50)) :
    EntranceGraph ε h T τ x := by
  have he' := g.formation.endpoints.separation.positive
  have hp := (half_pos (pow_pos he' 50)).trans_le hh.1
  have h₁ : h ≤ 1 := hh.2.trans (pow_le_one₀ he'.le he)
  have h₂ : h ≤ Family.rightFast.τ/4/ε :=
    (le_div_iff₀ he').mpr ((mul_le_of_le_one_left he'.le h₁).trans hs)
  refine ⟨g.tops.smooth.sub contDiff_const,fun y y' => ?_,fun y => ?_,
    fun y => (sub_lt_self (T y) hp).trans (g.tops.horizon_bound y),
    fun y => sub_lt_self _ hp,fun i => ?_⟩
  · unfold lowered
    linarith only [g.tops.slope y y']
  · unfold lowered
    have hf := floor g y
    rw [show Family.rightFast.τ/2/ε = 2*(Family.rightFast.τ/4/ε) by ring] at hf
    linarith only [hf,h₂]
  · filter_upwards [g.tops.flat i] with y hy
    exact congrArg (· - h) (hy.trans (g.tops.contact i))

theorem lower_spacing (hr : 0 < r) :
    ∃ m > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {h}, ε^50/2 ≤ h → ∀ z, Below (lowered T h) z → Enough U (m * ε^51) z := by
  obtain ⟨A,ha,hw⟩ := weighted hr
  let M := ∑ i, A i
  have hi (i : Family) : A i ≤ M :=
    Finset.single_le_sum (f := A) (fun j _ => (ha j).le) (Finset.mem_univ i)
  have hm := (ha .rightFast).trans_le (hi _)
  refine ⟨1/(5*M),by positivity,?_⟩
  filter_upwards [hw] with ε w D C T U τ a x g h hh z hz ht i hii
  have he := g.formation.endpoints.separation.positive
  have hg := strip_gap g (w g) hh hz ht hii
  have hl := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (abs_nonneg _) : ε^50 ≤ |τ i-z.1|+ε^50) he.le).trans hg
  have hj := nonneg_of_mul_nonneg_right ((mul_pos he (pow_pos he _)).le.trans hl)
    (by have := ha i; positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 5*M),one_mul]
  calc ε^51 = ε*ε^50 := by ring
       _ ≤ _ := hl
       _ ≤ _ := by rw [mul_comm _ (5*M)]; exact mul_le_mul_of_nonneg_right
                     (mul_le_mul_of_nonneg_left (hi i) (by norm_num)) hj

structure OnGraph (ε B m : ℝ) (n : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile)
    (τ x : Family → ℝ) : Prop where
  graphs : ∀ h ∈ Icc (ε^50/2) (ε^50), EntranceGraph ε h T τ x
  gap : ∀ h ≥ ε^50/2, ∀ z, Below (lowered T h) z → Enough U (m*ε^51) z
  pointwise : ∀ h ≥ ε^50/2, ∀ z, Below (lowered T h) z → size U z ≤ majorant ε B τ z.1
  continuous : Continuous (majorant ε B τ)
  positive : ∀ t, 0 < majorant ε B τ t
  integral : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ horizon/ε →
    (∫ u in s..t, majorant ε B τ u) ≤ cost horizon B * (1+|Real.log ε|)
  power : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ horizon/ε →
    ∀ f : ℝ → ℝ, IntervalIntegrable f volume s t →
    (∀ u ∈ Icc s t, f u ≤ majorant ε B τ u) →
    Real.exp (∫ u in s..t, f u) ≤ (ε^n)⁻¹

theorem regular_graph (hr : 0 < r) :
    ∃ (B m : ℝ) (n : ℕ), 0 < B ∧ 0 < m ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x → OnGraph ε B m n T U τ x := by
  obtain ⟨B,hb,hg⟩ := gradient hr
  obtain ⟨m,hm,hs⟩ := lower_spacing hr
  obtain ⟨n,hn⟩ := gronwall horizon_pos hb
  refine ⟨B,m,n,hb,hm,?_⟩
  have hp : 0 < Family.rightFast.τ/4 := by have := Family.rightFast.τ_pos; positivity
  filter_upwards [hg,hs,hn,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε grad gap power small he D C T U τ a x g
  have h₀ := g.formation.endpoints.separation.positive
  exact ⟨fun _ hh => entrance g (le_of_lt he) (le_of_lt small) hh,
    fun _ hh => gap g hh,fun _ hh => grad g hh,majorant_continuous h₀ _ _,
    majorant_pos h₀ hb τ,fun _ _ => subinterval h₀ (le_of_lt he) horizon_pos.le hb (time_range g),
    power τ (time_range g)⟩

end MHDFourCusp.RegularCost
end
