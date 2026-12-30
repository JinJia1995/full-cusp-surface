import MHDFourCusp.TiltedJointPrices

/-!
# First loss of spacing on a continued window

The conclusion is a first contact, not existence of the physical
continuation. Only the minimum and spacing extend continuously to the
comparison horizon. No energy or derivative of a jet is evaluated at
the contact. All differential tests are confined to positive prefixes.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set

variable {X : Type*}
  {J D : ℝ → X → ℝ} {m F W : ℝ → ℝ} {a b t T ε K R B L Λ U G₉ G₄ G₁ : ℝ}
  {i : Family}

def fastFactor (i : Family) : ℝ := (1003/1000:ℝ)*i.k

theorem fastFactor_pos (i : Family) : 0 < fastFactor i :=
  mul_pos (by norm_num) i.k_pos

/-- The only input at the comparison horizon is continuity of m.
In particular no positive lower bound on m is assumed there. -/
theorem first_spacing_zero (cm : ContinuousOn m (Icc a b)) (ha : 0 < m a)
    {c : ℝ} (hab : a ≤ b) (hdeadline : m a ≤ c*(b-a))
    (hc : (∀ s ∈ Icc a b, 0 < m s) → Time.Clock m a b c) :
    ∃ T ∈ Ioc a b, m T = 0 ∧ ∀ s ∈ Ico a T, 0 < m s := by
  have hn : ∃ t ∈ Icc a b, m t ≤ 0 := by
    by_contra! hp
    have h := hc hp
    have hu : m b ≤ m a + ∫ _ in a..b, -c :=
      Top.integrate_right hab cm continuousOn_const h.falls
    rw [intervalIntegral.integral_const,smul_eq_mul] at hu
    linarith only [hdeadline,hu,h.pos b (right_mem_Icc.mpr hab)]
  obtain ⟨u,hu,hum⟩ := hn
  let Z := m ⁻¹' ({0} : Set ℝ) ∩ Icc a b
  have hz : IsCompact Z := by
    obtain ⟨V,hV,eq⟩ := continuousOn_iff_isClosed.mp cm {0} isClosed_singleton
    unfold Z
    rw [eq]
    exact isCompact_Icc.inter_left hV
  have root (s) (hs : s ∈ Icc a b) (h : m s ≤ 0) : ∃ z ∈ Icc a s, m z = 0 :=
    intermediate_value_Icc' hs.1 (cm.mono (Icc_subset_Icc_right hs.2)) ⟨h,ha.le⟩
  obtain ⟨v,hv,ev⟩ := root u hu hum
  obtain ⟨T,hT,hmin⟩ := hz.exists_isLeast ⟨v,ev,hv.1,hv.2.trans hu.2⟩
  have eT : m T = 0 := hT.1
  have hat : a < T := lt_of_le_of_ne hT.2.1 (by rintro rfl; exact ha.ne' eT)
  refine ⟨T,⟨hat,hT.2.2⟩,eT,fun s hs => ?_⟩
  by_contra! h
  obtain ⟨z,hz',ez⟩ := root s ⟨hs.1,hs.2.le.trans hT.2.2⟩ h
  exact not_lt_of_ge (hmin (show z ∈ Z from ⟨ez,hz'.1,
    hz'.2.trans (hs.2.le.trans hT.2.2)⟩)) (hz'.2.trans_lt hs.2)

/-- Integrate the velocity of each individual label. This also bounds
the minimum even when its active label changes between the two times. -/
theorem spacing_cone {c d : ℝ}
    (hJ : ∀ z, ContinuousOn (fun u => J u z) (Icc a T))
    (hd : ∀ u ∈ Ico a T, ∀ z, HasDerivAt (fun v => J v z) (D u z) u ∧
      -d ≤ D u z ∧ D u z ≤ -c)
    (hl : ∀ u ∈ Icc a T, IsLeast (range (J u)) (m u))
    (ht : t ∈ Icc a T) :
    (∀ z, c*(T-t) ≤ J t z - J T z ∧ J t z - J T z ≤ d*(T-t)) ∧
      c*(T-t) ≤ m t - m T ∧ m t - m T ≤ d*(T-t) := by
  have h (z) : c*(T-t) ≤ J t z - J T z ∧ J t z - J T z ≤ d*(T-t) := by
    have hj := (hJ z).mono (Icc_subset_Icc_left (b := T) ht.1)
    have h₁ : J T z ≤ J t z + ∫ _ in t..T, -c := by
      refine Top.integrate_right ht.2 hj continuousOn_const ?_
      intro u hu
      have h := hd u ⟨ht.1.trans hu.1,hu.2⟩ z
      exact ⟨_,h.1.hasDerivWithinAt,h.2.2⟩
    have h₂ : -J T z ≤ -J t z + ∫ _ in t..T, d := by
      refine Top.integrate_right (E := fun u => -J u z) ht.2 hj.neg continuousOn_const ?_
      intro u hu
      have h := hd u ⟨ht.1.trans hu.1,hu.2⟩ z
      exact ⟨_,h.1.neg.hasDerivWithinAt,neg_le.mp h.2.1⟩
    rw [intervalIntegral.integral_const,smul_eq_mul] at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  have hm := hl t ht
  have hT := hl T (right_mem_Icc.mpr (ht.1.trans ht.2))
  obtain ⟨z,hz⟩ := hm.1
  obtain ⟨y,hy⟩ := hT.1
  refine ⟨h,?_,?_⟩
  · linarith only [(h z).1,hz,hT.2 (show J T z ∈ range (J T) from ⟨z,rfl⟩)]
  · linarith only [(h y).2,hy,hm.2 (show J t y ∈ range (J t) from ⟨y,rfl⟩)]

/-- A collar lower bound is only needed at entry, not throughout the slab. -/
theorem collar_survives {η : ℝ} (he : 0 < ε)
    (hh : fastFactor i * (R / clockFactor i) * ε^46 ≤ η)
    (ht : t-a ≤ R / clockFactor i * ε^49)
    {j₀ j : ℝ} (hj : 2*η*ε^4 ≤ j₀) (hf : j₀-j ≤ fastFactor i*ε*(t-a)) :
    η*ε^4 ≤ j := by
  have h := mul_le_mul_of_nonneg_left ht (mul_pos (fastFactor_pos i) he).le
  have h' := mul_le_mul_of_nonneg_right hh (pow_nonneg he.le 4)
  linarith only [hj,hf,h,h']

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
