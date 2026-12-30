import MHDFourCusp.TiltedChartTerminal
import MHDFourCusp.TiltedChartCompare

/-!
# A small transverse fibre of the flat terminal trace

The common first-order motion cancels on the fibre through a contact.
The terminal time jet is compared to the entrance jet, not just to the
fixed-width rate cone.  No value of the chart at the top is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Topology Set
open FullBoundary (Problem Development)
open PressureRows (Chart)

variable {P : Problem 2 State} {u : Development P}
  {a b' : Strip.Point 2} {F : Point → Point} {q : Chart} {i : Family}
  {T ε B K c b : ℝ} {G : Icc a b' → ℝ}

/-- First-order expansion at the entrance. Both replacing the terminal
jet and integrating the remainder cost at most `B*T^2`. -/
theorem Dynamics.entry_spacing (dyn : Dynamics u q F T G i ε B)
    (hT : 0 < T) (y : Icc a b')
    (rate : |(jet [none] (state q ∘ F) (atLabel 0 y)).2.1.1 + ε*i.k| ≤ K*ε^2) :
    0 ≤ B ∧ |G y - q.J (F (atLabel 0 y)) + T*(ε*i.k)| ≤ K*ε^2*T + 2*B*T^2 := by
  obtain ⟨_,_,_,_,v,_,_,diff,err,_⟩ := dyn
  have h₀ : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have rem := diff.remainder 0 h₀ y
  have hd := err 0 h₀ y
  rw [sub_zero] at hd rem
  let w := v y - jet [none] (state q ∘ F) (atLabel 0 y)
  have dv : |(v y).2.1.1 - (jet [none] (state q ∘ F) (atLabel 0 y)).2.1.1| ≤ B*T := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans ((norm_snd_le w).trans hd))
  refine ⟨nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hd) hT,?_⟩
  obtain ⟨r₁,r₂⟩ := abs_le.mp rem
  obtain ⟨d₁,d₂⟩ := abs_le.mp dv
  obtain ⟨e₁,e₂⟩ := abs_le.mp rate
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [r₂,mul_le_mul_of_nonneg_left d₁ hT.le,mul_le_mul_of_nonneg_left e₁ hT.le]
  · linarith only [r₁,mul_le_mul_of_nonneg_left d₂ hT.le,mul_le_mul_of_nonneg_left e₂ hT.le]

def flatCost (i : Family) (c K B : ℝ) : ℝ :=
  K * (fastFactor i / c) + 2*K + 8*B

def flatThreshold (i : Family) (c K B : ℝ) : ℝ :=
  max 1 (80 * flatCost i c K B / clockFactor i)

/-- The required tilt depends only on entrance and trace constants, not
on the chart, the development, the cell, or the terminal time. -/
theorem flat_small_at (hc : 0 < c) (hb : flatThreshold i c K B ≤ b)
    (he : ε ∈ Ioc 0 1) (H : History (Icc a b') i ε)
    (dyn : Dynamics u q F H.T H.G i ε B)
    (hJ : ∀ y, H.J 0 y = q.J (F (atLabel 0 y)))
    (floor : ∀ y, c*ε^51 ≤ H.J 0 y)
    (osc : ∀ y z : Icc a b', y.val 0 = z.val 0 → |H.J 0 y - H.J 0 z| ≤ K*ε^52)
    (rate : ∀ y : Icc a b', |(jet [none] (state q ∘ F) (atLabel 0 y)).2.1.1 + ε*i.k| ≤ K*ε^2) :
    ∃ hi ≥ H.T, hi < H.T*(1+(ε*b)/20) ∧
      ∃ x ∈ Icc (a 0) (b' 0), ∀ y : Icc a b', y.val 0 = x →
        H.G y ≤ clockFactor i*ε/2*(hi-H.T) := by
  unfold flatThreshold at hb
  have hbp : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans hb)
  have step : flatCost i c K B ≤ clockFactor i * b / 80 := by
    have w := (div_le_iff₀ (clockFactor_pos i)).mp ((le_max_right _ _).trans hb)
    linarith only [w]
  obtain ⟨z,hz,upper⟩ := H.last.contact
  have ht := H.positive
  have h₀ : (0:ℝ) ∈ Ico 0 H.T := ⟨le_rfl,ht⟩
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (rate z)) (pow_pos he.1 2)
  have estimate (y : Icc a b') := dyn.entry_spacing ht y (rate y)
  have hB := (estimate z).1
  have est (y : Icc a b') : |H.G y - H.J 0 y + H.T*(ε*i.k)| ≤ K*ε^2*H.T + 2*B*H.T^2 := by
    rw [hJ y]
    exact (estimate y).2
  have cap := (floor z).trans (upper 0 h₀).2.2
  rw [sub_zero] at cap
  have scaled : ε^52 ≤ (fastFactor i / c)*ε^2*H.T := by
    apply le_of_mul_le_mul_left _ hc
    calc
      _ = (c*ε^51)*ε := by ring
      _ ≤ (fastFactor i*ε*H.T)*ε := mul_le_mul_of_nonneg_right cap he.1.le
      _ = _ := by field_simp; ring
  have dur : H.T^2 ≤ 2*ε^2*H.T := by
    have hpow : ε^50 ≤ ε^2 := pow_le_pow_of_le_one he.1.le he.2 (by decide)
    rw [sq H.T]
    exact mul_le_mul_of_nonneg_right (by linarith only [H.last.duration,hpow,sq_nonneg ε]) ht.le
  have pos := mul_pos he.1 hbp
  let hi := H.T * (1+(ε*b)/40)
  have ord : H.T ≤ hi := le_mul_of_one_le_right ht.le (by linarith only [pos])
  have narrow : hi < H.T * (1+(ε*b)/20) := mul_lt_mul_of_pos_left (by linarith only [pos]) ht
  refine ⟨hi,ord,narrow,z.val 0,⟨z.property.1 0,z.property.2 0⟩,?_⟩
  intro y hy
  have bound : H.G y ≤ flatCost i c K B * ε^2 * H.T := by
    unfold flatCost
    have du := mul_le_mul_of_nonneg_left dur hB
    have sc := mul_le_mul_of_nonneg_left scaled hK
    linarith only [(abs_le.mp (est y)).2,(abs_le.mp (est z)).1,hz,(abs_le.mp (osc y z hy)).2,du,sc]
  refine bound.trans ?_
  calc
    _ ≤ (clockFactor i*b/80)*ε^2*H.T := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right step (sq_nonneg _)) ht.le
    _ = clockFactor i*ε/2*(hi-H.T) := by unfold hi; ring

theorem flat_small (i : Family) (c K B : ℝ) (hc : 0 < c) :
    ∃ b₀ > (0 : ℝ), ∀ b ≥ b₀, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {P : Problem 2 State} {u : Development P} {q : Chart} {F : Point → Point}
      {a b' : Strip.Point 2} (H : History (Icc a b') i ε),
      Dynamics u q F H.T H.G i ε B →
      (∀ y, H.J 0 y = q.J (F (atLabel 0 y))) →
      (∀ y, c*ε^51 ≤ H.J 0 y) →
      (∀ y z : Icc a b', y.val 0 = z.val 0 → |H.J 0 y - H.J 0 z| ≤ K*ε^52) →
      (∀ y : Icc a b', |(jet [none] (state q ∘ F) (atLabel 0 y)).2.1.1 + ε*i.k| ≤ K*ε^2) →
      ∃ hi ≥ H.T, hi < H.T*(1+(ε*b)/20) ∧
        ∃ x ∈ Icc (a 0) (b' 0), ∀ y : Icc a b', y.val 0 = x →
          H.G y ≤ clockFactor i*ε/2*(hi-H.T) := by
  refine ⟨flatThreshold i c K B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro b hb
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε he
  intro P u q F a b' H dyn eq floor osc rate
  exact flat_small_at hc hb ⟨he.1,he.2.le⟩ H dyn eq floor osc rate

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.flat_small
