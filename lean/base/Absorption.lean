import Energy

/-!
# Pointwise estimates before spatial integration

Here x and y are the two central lengths in Section 10, extended by zero
off the central set. The variable u measures the source paired with x,
including its fixed coefficient. It is controlled only in the integral.
In particular, the estimate below does not require a pointwise bound on
the commutator Q in terms of the columns.
-/
namespace Cusp.Absorption
open Set

/-- The original square is essential for the factor multiplying p. The
estimate never replaces the energy density by an equivalent norm. -/
theorem principal {J μ c q D p L z s e R f : ℝ}
    (hm : 0 < μ) (hJ : μ ≤ J) (hc : 0 < c) (hq : c ≤ -q)
    (hD : -D ≤ (1+1/20)*c) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (hz : 0 ≤ z) (hs : z ≤ s) (he : J*s ≤ e)
    (hf : f ≤ 2*p*(-D)*z + L*s + R) :
    f ≤ (2*(1+1/20)*p*(-q/μ) + L/μ)*e + R := by
  have he' := (mul_le_mul_of_nonneg_right hJ (hz.trans hs)).trans he
  have hze : μ*z ≤ e := (mul_le_mul_of_nonneg_left hs hm.le).trans he'
  have hdq : -D ≤ (1+1/20)*(-q) :=
    hD.trans (mul_le_mul_of_nonneg_left hq (by norm_num))
  have hw : 0 ≤ -q / μ := div_nonneg (hc.le.trans hq) hm.le
  have h1 : 2*p*(-D)*z ≤ 2*(1+1/20)*p*(-q/μ)*e := by
    calc
      _ ≤ 2*p*((1+1/20)*(-q))*z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdq (by positivity)) hz
      _ = 2*(1+1/20)*p*(-q/μ)*(μ*z) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hze (by positivity)
  have h2 : L*s ≤ L/μ*e := by
    calc
      _ = L/μ * (μ*s) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he' (div_nonneg hL hm.le)
  rw [add_mul]
  exact hf.trans (add_le_add (add_le_add h1 h2) le_rfl)

/-- The right derivative is uniquely determined, including a tie. -/
theorem rate {a b c t q : ℝ} {μ : ℝ → ℝ} (hw : Time.Clock μ a b c)
    (ht : t ∈ Ico a b) (hd : HasDerivWithinAt μ q (Ici t) t) : c ≤ -q := by
  obtain ⟨v,dv,hv⟩ := hw.falls t ht
  have h := uniqueDiffOn_Ici t t left_mem_Ici
  have eq : q = v := (hd.derivWithin h).symm.trans (dv.derivWithin h)
  linarith only [eq,hv]

/-- The fixed coefficient A controls the noncommuting matrix term.
The source u is estimated by ∫u² ≤ G (∫x² + ∫y² + μ^(-3/5) F²).
Its coefficient G has to be fixed before choosing ν and δ. -/
noncomputable def cost (A G ζ : ℝ) := A + A^2 / (4*ζ) + G / (4*ζ) + ζ

theorem square {ζ : ℝ} (hζ : 0 < ζ) (x y : ℝ) :
    x*y ≤ ζ*y^2 + 1/(4*ζ)*x^2 := by
  have h : x*y - ζ*y^2 ≤ x^2/(4*ζ) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*ζ)).mpr
    linarith only [sq_nonneg (x-2*ζ*y)]
  rw [show 1/(4*ζ)*x^2 = x^2/(4*ζ) by ring]
  linarith only [h]

/-- Separate the source using one common parameter ζ. Scale the second
square by G so that an L² estimate on u loses only ζ on y². -/
theorem central {c₀ cM A G ζ ν δ D x y u r f : ℝ}
    (hζ : 0 < ζ) (hG : 0 < G)
    (hf : f ≤ -c₀*(x^2+y^2) - ν*cM*x^2 + D*ν*δ*(x^2+y^2) +
        A*(x^2+x*y) + x*u + r) :
    f ≤ (-c₀ + ζ + D*ν*δ)*y^2 +
        (-c₀ - ν*cM + A + A^2/(4*ζ) + G/(4*ζ) + D*ν*δ)*x^2 +
        (ζ/G)*u^2 + r := by
  have h1 := square hζ (A*x) y
  have h2 := square (div_pos hζ hG) x u
  rw [show 1/(4*(ζ/G)) = G/(4*ζ) by field_simp] at h2
  rw [show 1/(4*ζ)*(A*x)^2 = A^2/(4*ζ)*x^2 by ring] at h1
  linarith only [hf,h1,h2]

theorem combine {c₀ cM A G ζ ν δ D X Y U E R W f : ℝ}
    (hc : 0 < c₀) (hζ : 0 < ζ) (hG : 0 < G)
    (hu : U ≤ G*(X^2+Y^2+E)) (hr : R ≤ W)
    (hf : f ≤ (-c₀ + ζ + D*ν*δ)*Y^2 +
        (-c₀ - ν*cM + A + A^2/(4*ζ) + G/(4*ζ) + D*ν*δ)*X^2 +
        (ζ/G)*U + R) :
    f ≤ (-c₀ + 2*ζ + D*ν*δ)*Y^2 +
        (-ν*cM + cost A G ζ + D*ν*δ)*X^2 + (W + ζ*E) := by
  have h := mul_le_mul_of_nonneg_left hu (div_pos hζ hG).le
  rw [← mul_assoc, div_mul_cancel₀ _ hG.ne'] at h
  unfold cost
  linarith only [hf,h,hr,mul_nonneg hc.le (sq_nonneg X)]

/-- Convert all the integrable powers to a common power for each order. -/
theorem powers {μ s t F : ℝ} (hm : 0 < μ) (hm1 : μ ≤ 1) (hst : s ≤ t) :
    μ ^ (-s) * F^2 ≤ μ ^ (-t) * F^2 :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hm hm1
    (neg_le_neg hst)) (sq_nonneg F)

end Cusp.Absorption
