import MHDFourCusp.PressureWindow

/-!
# The same pressure window for the four families

The label is the pressure increment divided by ε hᵢ′(aᵢ).
Both the row and the width are determined without using any
unknown perturbed solution.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure PlaneRays Regional Set Filter Topology
open scoped ContDiff

def denom (i : Family) (ε : ℝ) := ε * Pressure.slope i

theorem denom_ne (i : Family) {ε : ℝ} (he : 0 < ε) : denom i ε ≠ 0 :=
  mul_ne_zero he.ne' (slope_ne _)

variable {i : Family} {U : Field} {ε η D r B R s y : ℝ} {C τ a x : Family → ℝ}
  {T : ℝ → ℝ} {K : Set State}

theorem window_radius (B : ℝ) :
    ∃ R ∈ Ioo (0:ℝ) (1/2), ∀ i : Family, B*R < (1/8)*|Pressure.slope i| := by
  have small : ∀ᶠ R in 𝓝 (0:ℝ), ∀ i, B*R < (1/8)*|Pressure.slope i| := by
    refine eventually_all.mpr fun i => ?_
    apply (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
    simpa using mul_pos (by norm_num : (0:ℝ) < 1/8) (abs_pos.mpr (slope_ne i))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))).and
    (eventually_nhdsWithin_of_eventually_nhds small)).exists

theorem window_drift (B η : ℝ) (hR : 0 < R) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, B * ε^3 * (2*η) ≤ R/8 * |denom i ε| := by
  refine eventually_all.mpr fun i => ?_
  have hs : ∀ᶠ ε in 𝓝 (0:ℝ), B * ε^2 * (2*η) < R/8 * |Pressure.slope i| := by
    apply (show Continuous (fun ε : ℝ => B*ε^2*(2*η)) by fun_prop).continuousAt.eventually_lt
      continuousAt_const
    simpa using mul_pos (div_pos hR (by norm_num : (0:ℝ) < 8)) (abs_pos.mpr (slope_ne i))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs,self_mem_nhdsWithin] with ε hε hp
  have he : 0 < ε := hp
  rw [denom,abs_mul,abs_of_pos he]
  convert mul_le_mul_of_nonneg_left hε.le he.le using 1 <;> ring

theorem pressure_strip (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i))
    (P : PressureJets i U ((timingData i).time ε-η) (τ i) (a i))
    (hR : R ∈ Ioo (0:ℝ) (1/2)) (hl : B*R < (1/8)*|Pressure.slope i|)
    (hd : B * ε^3 * (2*η) ≤ R/8 * |denom i ε|)
    (hc : |P.μ (denom i ε) (τ i,a i)-1| < 1/8) :
    Strip (ch.pressure (denom i ε)) (Ioc ((timingData i).time ε-η) (τ i)) (a i) R ∧
      ∀ s ∈ Ioc ((timingData i).time ε-η) (τ i), ∀ y ∈ Icc (a i-R) (a i+R),
        |P.μ (denom i ε) (s,y)-1| < 1/2 := by
  have he := c.pos
  have hden := abs_pos.mpr (denom_ne i he)
  have hy' {y} (hy : y ∈ Icc (a i-R) (a i+R)) : y ∈ inner (a i) :=
    ⟨by linarith only [hR.2,hy.1],by linarith only [hR.2,hy.2]⟩
  have drift (s) (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i)) (k : ℕ) (hk : k ≤ 6) :
      |(P.F k 0 (s,a i)-P.F k 0 (τ i,a i))/denom i ε| ≤ R/8 := by
    rw [abs_div,div_le_iff₀ hden]
    exact (vertical_pressure h c P hs k hk).trans hd
  have bound (s) (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i))
      (y) (hy : y ∈ Icc (a i-R) (a i+R)) : |P.μ (denom i ε) (s,y)-1| < 1/2 := by
    have h₁ : |P.μ (denom i ε) (s,y)-P.μ (denom i ε) (s,a i)| < 1/8 := by
      rw [PressureJets.μ,PressureJets.μ,←sub_div,abs_div,div_lt_iff₀ hden]
      have le : |y-a i| ≤ R := abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
      refine (horizontal_pressure h c P hs (hy' hy)).trans_lt
        ((mul_le_mul_of_nonneg_left le (mul_pos c.cost he).le).trans_lt ?_)
      rw [denom,abs_mul,abs_of_pos he]
      convert mul_lt_mul_of_pos_left hl he using 1 <;> ring
    have h₂ : |P.μ (denom i ε) (s,a i)-P.μ (denom i ε) (τ i,a i)| ≤ R/8 := by
      rw [PressureJets.μ,PressureJets.μ,←sub_div]
      exact drift s hs 1 (by decide)
    rw [abs_lt] at hc h₁ ⊢
    rw [abs_le] at h₂
    constructor <;> linarith only [hc.1,hc.2,h₁.1,h₁.2,h₂.1,h₂.2,hR.2]
  refine ⟨⟨hR.1,?_,?_⟩,bound⟩
  · intro s hs
    have hv := drift s hs 0 (by decide)
    rw [P.state ch (show (s,a i) ∈ closed _ _ _ from ⟨hs,middle _⟩),
      P.state ch (show (τ i,a i) ∈ closed _ _ _ from
        ⟨right_mem_Ioc.mpr ch.start,middle _⟩)] at hv
    exact hv
  · intro s hs y hy
    rw [P.mu_eq ch _ (q := (s,y)) ⟨hs,hy' hy⟩]
    linarith only [(abs_lt.mp (bound s hs y hy)).1]

theorem uniform_pressure (η : ℝ) (C : Family → ℝ) :
    ∃ R ∈ Ioo (0:ℝ) (1/2), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D r T U τ a x}, Ready ε η D r C T U τ a x →
      ∀ i (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i)),
        Strip (ch.pressure (denom i ε)) (Ioc ((timingData i).time ε-η) (τ i)) (a i) R ∧
        ∀ s ∈ Ioc ((timingData i).time ε-η) (τ i), ∀ y ∈ Icc (a i-R) (a i+R),
          |deriv (fiber (ch.pressure (denom i ε)) s) y - 1| < 1/2 := by
  obtain ⟨K,B,hc⟩ := controlled
  obtain ⟨R,hR,hl⟩ := window_radius B
  refine ⟨R,hR,?_⟩
  filter_upwards [hc,window_drift B η hR.1,center_slope B C (1/8) (by norm_num)]
    with ε c hd hs D r T U τ a x h i ch
  obtain ⟨_,hK⟩ := h.band i
  obtain ⟨P⟩ := hK.pressure_jets (h.edges i)
  obtain ⟨h₁,h₂⟩ := pressure_strip h c ch P hR (hl i) (hd i) (hs h c i P)
  refine ⟨h₁,fun s ht y hy => ?_⟩
  have hmem : y ∈ inner (a i) := ⟨by linarith only [hR.2,hy.1],by linarith only [hR.2,hy.2]⟩
  rw [P.mu_eq ch _ (q := (s,y)) ⟨ht,hmem⟩]
  exact h₂ s ht y hy

end MHDFourCusp.Terminal
end
