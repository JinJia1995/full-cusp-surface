import MHDFourCusp.TiltedChartTrial

/-!
# Transport of the physical entrance rate to all trial clocks

Differentiate just one label ray. Its clock is prescribed, even when
the map away from that ray has no specified derivative. The only loss
besides the original rate error is the product of the leading rate
and the deviation of the clock speed from one. No trial is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology
open PressureRows (Chart D)
open Divergence (dt)
open FullCover (Angles Slope qCos vSin rate)
open History (speed)

variable {q q₀ : Chart} {F : Point → Point} {a b : Strip.Point 2}
  {t₀ ε A d : ℝ} {i : Family} {p : Slope}

/-- Equality of the spacing germs identifies the original physical
time derivative; the multiplier is the actual speed on this ray. -/
theorem entry_rate_eq {y : Strip.Point 2} {g : ℝ}
    (clock : ∀ᶠ s in 𝓝 (0 : ℝ), F (atLabel s y) = atLabel (t₀+s*g) y)
    (diff : DifferentiableAt ℝ (state q ∘ F) (atLabel 0 y))
    (germ : q.J =ᶠ[𝓝 (atLabel t₀ y)] q₀.J)
    (smooth : DifferentiableAt ℝ q₀.J (atLabel t₀ y)) :
    (jet [none] (state q ∘ F) (atLabel 0 y)).2.1.1 = g * D dt q₀.J (atLabel t₀ y) := by
  have ray : HasDerivAt (fun s => atLabel s y) dt 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const dt).add_const
      (Cartesian.spatial 2 y)
  have shifted : HasDerivAt (fun s => atLabel (t₀+s*g) y) (g • dt) 0 := by
    simpa only [one_mul] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const g).const_add t₀).smul_const dt).add_const
        (Cartesian.spatial 2 y)
  let j := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
  have left := j.hasFDerivAt.comp_hasDerivAt 0 (diff.hasFDerivAt.comp_hasDerivAt 0 ray)
  have right : HasDerivAt (fun s => q₀.J (atLabel (t₀+s*g) y))
      (g * D dt q₀.J (atLabel t₀ y)) 0 := by
    have sm : DifferentiableAt ℝ q₀.J (atLabel (t₀+0*g) y) := by simpa using smooth
    simpa only [Function.comp_def,zero_mul,add_zero,map_smul,smul_eq_mul,D] using
      sm.hasFDerivAt.comp_hasDerivAt 0 shifted
  refine HasDerivAt.unique (left.congr_of_eventuallyEq ?_) right
  have approach : Tendsto (fun s => atLabel (t₀+s*g) y) (𝓝 0) (𝓝 (atLabel t₀ y)) := by
    simpa only [zero_mul,add_zero] using shifted.continuousAt.tendsto
  filter_upwards [clock,approach.eventually germ] with s hs h
  change q₀.J (atLabel (t₀+s*g) y) = q.J (F (atLabel s y))
  rw [hs,h]

/-- The time derivative is forced to be nonzero by a sufficiently
accurate physical entrance estimate. This can supply the differentiability
argument to the ray lemma even if only the rate was recorded. -/
theorem entry_rate_smooth {x : Point} (he : 0 < ε) (small : A*ε < i.k)
    (base : |D dt q₀.J x + ε*i.k| ≤ A*ε^2) : DifferentiableAt ℝ q₀.J x := by
  by_contra bad
  rw [D,fderiv_zero_of_not_differentiableAt bad,ContinuousLinearMap.zero_apply,zero_add,
    abs_of_pos (mul_pos he i.k_pos)] at base
  linarith only [base,mul_lt_mul_of_pos_right small he]

theorem speed_deviation {κ : ℝ} (hk : 0 < κ) (hp : ‖p‖ ≤ κ) (θ : Angles) :
    |speed κ p θ - 1| ≤ 6*κ := by
  have bound := (abs_real_inner_le_norm p (vSin θ)).trans
    (mul_le_mul hp (FullCover.vSin_norm θ) (norm_nonneg _) hk.le)
  have lower : -κ*4 ≤ qCos κ θ := by
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hk.le)
    linarith only [Real.neg_one_le_cos (θ 0),Real.neg_one_le_cos (θ 1)]
  unfold speed rate
  rw [abs_le]
  constructor <;> linarith only [lower,FullCover.qCos_nonpos hk θ,abs_le.mp bound,hk]

theorem entry_rate_flat
    (clock : ∀ s, ∀ y : Icc a b, F (atLabel s y) = atLabel (t₀+s*1) y)
    (diff : ∀ y : Icc a b, DifferentiableAt ℝ (state q ∘ F) (atLabel 0 y))
    (germ : ∀ y : Icc a b, q.J =ᶠ[𝓝 (atLabel t₀ y)] q₀.J)
    (smooth : ∀ y : Icc a b, DifferentiableAt ℝ q₀.J (atLabel t₀ y))
    (base : ∀ y : Icc a b, |D dt q₀.J (atLabel t₀ y) + ε*i.k| ≤ A*ε^2) :
    ∀ y : Icc a b, |(jet [none] (state q ∘ F) (atLabel 0 y)).2.1.1 + ε*i.k| ≤ A*ε^2 := by
  intro y
  rw [entry_rate_eq (g := 1) (Eventually.of_forall fun s => clock s y)
    (diff y) (germ y) (smooth y),one_mul]
  exact base y

/-- Uniform in the centre and slope, with the order of quantifiers of
the rate field in the trial constructor. -/
theorem entry_rate_tilted (he : 0 < ε) (hk : 0 < ε*d) (sm : ε*d ≤ 1/12)
    (hp : ‖p‖ ≤ ε*d) (z : Angles)
    (clock : ∀ s, ∀ y : Icc a b,
      F (atLabel s y) = atLabel (t₀+s*speed (ε*d) p (offset z y)) y)
    (diff : ∀ y : Icc a b, DifferentiableAt ℝ (state q ∘ F) (atLabel 0 y))
    (germ : ∀ y : Icc a b, q.J =ᶠ[𝓝 (atLabel t₀ y)] q₀.J)
    (smooth : ∀ y : Icc a b, DifferentiableAt ℝ q₀.J (atLabel t₀ y))
    (base : ∀ y : Icc a b, |D dt q₀.J (atLabel t₀ y) + ε*i.k| ≤ A*ε^2) :
    ∀ y : Icc a b,
      |(jet [none] (state q ∘ F) (atLabel 0 y)).2.1.1 + ε*i.k| ≤ (2*A+6*d*i.k)*ε^2 := by
  intro y
  let g := speed (ε*d) p (offset z y)
  let v := D dt q₀.J (atLabel t₀ y)
  have dev : |g-1| ≤ 6*(ε*d) := speed_deviation hk hp _
  have up : |g| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [sm,abs_le.mp dev]
  rw [entry_rate_eq (g := g) (Eventually.of_forall fun s => clock s y)
    (diff y) (germ y) (smooth y)]
  rw [show g*v + ε*i.k = g*(v+ε*i.k) - (g-1)*(ε*i.k) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (mul_pos he i.k_pos)]
  exact (add_le_add (mul_le_mul up (base y) (abs_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_right dev (mul_pos he i.k_pos).le)).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.entry_rate_eq
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.entry_rate_flat
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.entry_rate_tilted
