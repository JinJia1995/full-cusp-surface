import MHDFourCusp.TiltedClockPullback

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows
open Filter Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem clock_inverse_at (t : E →L[ℝ] ℝ) (s : E) (g : E → ℝ) (x : E)
    (ht : t s = 1) (hg : g x ≠ 0)
    (hf : g (clockChange t s g x) = g x) :
    clockChange t s (fun y => (g y)⁻¹) (clockChange t s g x) = x := by
  have ht' : t (clockChange t s g x) = t x * g x := by
    simp only [clockChange,map_add,map_smul,ht,smul_eq_mul,mul_one]
    ring
  unfold clockChange at ⊢
  change (x + (t x * (g x - 1)) • s) +
    (t (clockChange t s g x) * ((g (clockChange t s g x))⁻¹ - 1)) • s = x
  rw [ht',hf,add_assoc,← add_smul]
  have he : t x * (g x - 1) + t x * g x * ((g x)⁻¹ - 1) = 0 := by
    field_simp [hg]
    <;> ring
  rw [he,zero_smul,add_zero]

theorem clock_native_gradient (t : E →L[ℝ] ℝ) (s b i : E)
    (g : E → ℝ) (x : E) (H L : E → F)
    (ht : t s = 1) (hb : t b = 0) (hi : t i = 0)
    (hg : DifferentiableAt ℝ g x) (hg0 : D s g x = 0) (hgb : D b g x = 0)
    (hn : g x ≠ 0) (hH : DifferentiableAt ℝ H (clockChange t s g x))
    (hL : H ∘ clockChange t s g =ᶠ[𝓝 x] L) :
    D s H (clockChange t s g x) = (g x)⁻¹ • D s L x ∧
      D b H (clockChange t s g x) = D b L x ∧
      D i H (clockChange t s g x) =
        D i L x - (t x * D i g x / g x) • D s L x := by
  have hs := (HasD.eval hH (g x • s)).comp (z := x) (a := s)
    (f := clockChange t s g) (clockChange_time t s g x hg ht hg0)
  have hside (j : E) (hj : t j = 0) :
      D j L x = D j H (clockChange t s g x) +
        (t x * D j g x) • D s H (clockChange t s g x) := by
    have hd := (HasD.eval hH (j + (t x * D j g x) • s)).comp (z := x) (a := j)
      (f := clockChange t s g) (clockChange_side t s g x j hg hj)
    have he := (hd.congr hL).value
    simpa only [D,map_add,map_smul] using he
  have he := (hs.congr hL).value
  have he' : D s L x = g x • D s H (clockChange t s g x) := by
    simpa only [D,map_smul] using he
  have htime : D s H (clockChange t s g x) = (g x)⁻¹ • D s L x := by
    rw [he', inv_smul_smul₀ hn]
  refine ⟨htime, ?_,?_⟩
  · simpa only [hgb,mul_zero,zero_smul,add_zero] using (hside b hb).symm
  · have hh : (t x * D i g x / g x) • D s L x =
        (t x * D i g x) • D s H (clockChange t s g x) := by
      rw [htime,smul_smul,div_eq_mul_inv]
    rw [hside i hi,hh,add_sub_cancel_right]

/-- Represent the pulled field in native coordinates by the reciprocal
clock, keeping exactly the original pulled field upon composition. -/
theorem clock_auxiliary_germ (t : E →L[ℝ] ℝ) (s : E) (g : E → ℝ)
    (L : E → F) (x : E) (ht : t s = 1)
    (hg : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t s g z) = g z) :
    (L ∘ clockChange t s (fun z => (g z)⁻¹)) ∘ clockChange t s g =ᶠ[𝓝 x] L :=
  hg.mono fun z hz => congrArg L (clock_inverse_at t s g z ht hz.1 hz.2)

/-- A transverse translation with zero time component commutes with
the clock map if the lapse is periodic under that translation. -/
theorem clock_translate (t : E →L[ℝ] ℝ) (s d : E) (g : E → ℝ)
    (hd : t d = 0) (hg : Function.Periodic g d) (x : E) :
    clockChange t s g (x+d) = clockChange t s g x + d := by
  simp only [clockChange,map_add,hd,add_zero,hg x]
  abel

end MHDFourCusp.MHD.PressureRows
