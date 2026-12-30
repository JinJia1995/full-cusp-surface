import MHDFourCusp.TiltedJointBootstrap

/-!
# Numerical choices for the three actual rate coefficients

After replacing ν by ν₀/ε the transport coefficient is fixed. The
normal curl is linear in ε, while both the fine and companion fees
are proportional to ε⁵. We keep the order of additions in the
pointwise theorem so that these bounds can be used without division
by a small spacing. The positive part below changes only the
integrable coefficients, never the critical coefficient.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set

def supplement (a b h : ℝ) := max h (-(a+b))

theorem supplement_nonneg (a b h : ℝ) : 0 ≤ a + (supplement a b h + b) := by
  have : -(a+b) ≤ supplement a b h := le_max_right _ _
  linarith only [this]

theorem paid_fine {m S f d F ε : ℝ} (a b c r s t : ℝ)
    (hm : 0 < m) (hd : 0 ≤ d)
    (hf : f ≤ F*ε^5*m^(-(9:ℝ)/10)*S^2) :
    f ≤ d + Closing.combinedRate (supplement a b (F*ε^5))
      (supplement c r 0) (supplement s t 0) m * S^2 := by
  have hp : F*ε^5 ≤ supplement a b (F*ε^5) := le_max_left _ _
  have h₄ : 0 ≤ supplement c r 0 := le_max_left _ _
  have h₁ : 0 ≤ supplement s t 0 := le_max_left _ _
  refine hf.trans (le_add_of_nonneg_of_le hd (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  unfold Closing.combinedRate
  exact ((mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hm.le _)).trans
    (le_add_of_nonneg_right (mul_nonneg h₄ (Real.rpow_nonneg hm.le _)))).trans
      (le_add_of_nonneg_right (mul_nonneg h₁ (Real.rpow_nonneg hm.le _)))

/-- All the inputs here are independent of ε. A₉ includes the actual
height ν₀; B, Γ and Y are respectively the lapse budget, clock
budget and normal curl factor. D is the density comparison. -/
theorem small_joint_prices (κ R D A₉ A₄ A₁ B Γ Y Cₐ F side rough : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 ≤ ε → ε ≤ δ →
      let b := Cₐ*ε^5
      let c := A₄+B*ε*Γ*Y
      exponentBound κ R ε
        (D*(A₉+(supplement A₉ b (F*ε^5)+b)))
        (D*(c+(supplement c side 0+side)))
        (D*(A₁+(supplement A₁ rough 0+rough))) ≤ Real.log 2 := by
  apply small_exponent_continuous κ R
    (g₉ := fun ε => D*(A₉+(supplement A₉ (Cₐ*ε^5) (F*ε^5)+Cₐ*ε^5)))
    (g₄ := fun ε => D*(A₄+B*ε*Γ*Y+(supplement (A₄+B*ε*Γ*Y) side 0+side)))
    (g₁ := fun _ => D*(A₁+(supplement A₁ rough 0+rough)))
  · unfold supplement; fun_prop
  · unfold supplement; fun_prop
  · exact continuous_const

/-- A common order is chosen before the order-dependent coefficients.
The amplitude can be reduced independently on each chart, then once
more for their intersection. -/
theorem four_choices (critical : Family → ℝ)
    (K R U L B : ℕ → Family → ℝ)
    (g₉ g₄ g₁ : ℕ → Family → ℝ → ℝ)
    (hB : ∀ N i, 0 < B N i)
    (h₉ : ∀ N i, Continuous (g₉ N i)) (h₄ : ∀ N i, Continuous (g₄ N i))
    (h₁ : ∀ N i, Continuous (g₁ N i)) :
    ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε, 0 < ε → ε ≤ δ → ∀ i : Family,
        (∀ p : ℝ, p ≤ N → 1 < Weights.b (Weights.s₀ 3) N p -
          (1+1/20)*p - critical i*ε/(2*(clockFactor i*ε))) ∧
        K N i*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε ∧
        (2*U N i/clockFactor i)*Real.sqrt (R N i)*ε^23 ≤ ε^5/2 ∧
        L N i*(R N i/clockFactor i)*ε^45 ≤ B N i/2 ∧
        exponentBound (clockFactor i) (R N i) ε (g₉ N i ε) (g₄ N i ε) (g₁ N i ε) ≤
          Real.log 2 := by
  obtain ⟨n,hn,horder⟩ := four_critical_orders critical clockFactor
  refine ⟨n,hn,?_⟩
  intro N hN
  obtain ⟨a,ha,_,hc⟩ := four_clock_margin (K N)
  obtain ⟨b,hb,_,hr⟩ := four_reserves (R N) (U N) (L N) (B N) (hB N)
  apply four_radii
  intro i
  obtain ⟨d,hd,hs⟩ := small_exponent_continuous (clockFactor i) (R N i)
    (h₉ N i) (h₄ N i) (h₁ N i)
  refine ⟨min a (min b d),lt_min ha (lt_min hb hd),?_⟩
  intro ε he hε
  obtain ⟨h₀,hrest⟩ := le_min_iff.mp hε
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp hrest
  exact ⟨horder N hN i ε he,hc ε he h₀ i,(hr ε he h₂ i).1,(hr ε he h₂ i).2,hs ε he.le h₃⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
