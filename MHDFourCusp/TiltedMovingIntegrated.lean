import MHDFourCusp.TiltedMovingZoom

/-!
# Repeated integration on a scaled moving interval

The stationary label changes with time. No time derivative of this
choice is needed. The spacing at the minimum is divided by the
true asymptotic compression rate times the remaining time.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7300
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Zoom
open Set Filter Topology
open TerminalTrace (uniform_primitive)

variable {τ d R β : ℝ} {A : ℝ → ℝ}
  {J D H P : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → State} {F : State}

theorem normalized_first (hd : 0 < d) (hR : 0 < R)
    (station : ∀ᶠ t in 𝓝[<] τ, D t (A t) = 0)
    (der : ∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc (-R) R,
      HasDerivAt (D t) (H t (label A d τ t s)) (label A d τ t s))
    (curve : TendstoUniformlyOn (fun t s => H t (label A d τ t s)) (fun _ => 6*β)
      (𝓝[<] τ) (Icc (-R) R)) :
    TendstoUniformlyOn (fun t s => D t (label A d τ t s) / scale d τ t) (fun s => 6*β*s)
      (𝓝[<] τ) (Icc (-R) R) := by
  refine uniform_primitive hR ?_ ?_ ?_ curve
  · filter_upwards [der,self_mem_nhdsWithin] with t ht live
    intro s hs
    have step := ((ht s hs).scomp s (label_step A d τ t s)).div_const (scale d τ t)
    rw [smul_eq_mul,mul_div_cancel_left₀ _ (positive hd live).ne'] at step
    exact step
  · intro s _
    simpa using (hasDerivAt_id' s).const_mul (6*β)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [station] with t ht
    simp [ht]

theorem normalized_spacing (hd : 0 < d) (hR : 0 < R)
    (rate : Tendsto (fun t => J t (A t)/(τ-t)) (𝓝[<] τ) (𝓝 d))
    (der : ∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc (-R) R,
      HasDerivAt (J t) (D t (label A d τ t s)) (label A d τ t s))
    (first : TendstoUniformlyOn (fun t s => D t (label A d τ t s) / scale d τ t)
      (fun s => 6*β*s) (𝓝[<] τ) (Icc (-R) R)) :
    TendstoUniformlyOn (fun t s => J t (label A d τ t s) / (scale d τ t)^2)
      (fun s => 1 + 3*β*s^2) (𝓝[<] τ) (Icc (-R) R) := by
  refine uniform_primitive hR ?_ ?_ ?_ first
  · filter_upwards [der,self_mem_nhdsWithin] with t ht live
    intro s hs
    have h := (positive hd live).ne'
    have step := ((ht s hs).scomp s (label_step A d τ t s)).div_const ((scale d τ t)^2)
    rw [smul_eq_mul,show ∀ x : ℝ, scale d τ t*x/(scale d τ t)^2 = x/scale d τ t by
      intro x; field_simp; ring] at step
    exact step
  · intro s _
    convert (((hasDerivAt_id' s).pow 2).const_mul (3*β)).const_add 1 using 1
    ring
  · have lim := rate.div_const d
    rw [div_self hd.ne'] at lim
    simp only [label_center,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t live
    rw [square hd live,div_div,mul_comm (τ-t)]

theorem normalized_position (hd : 0 < d) (hR : 0 < R)
    (der : ∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc (-R) R,
      HasDerivAt (P t) (J t (label A d τ t s)) (label A d τ t s))
    (spacing : TendstoUniformlyOn (fun t s => J t (label A d τ t s) / (scale d τ t)^2)
      (fun s => 1 + 3*β*s^2) (𝓝[<] τ) (Icc (-R) R)) :
    TendstoUniformlyOn (fun t s => (P t (label A d τ t s) - P t (A t))/(scale d τ t)^3)
      (fun s => s + β*s^3) (𝓝[<] τ) (Icc (-R) R) := by
  refine uniform_primitive hR ?_ ?_ ?_ spacing
  · filter_upwards [der,self_mem_nhdsWithin] with t ht live
    intro s hs
    have h := (positive hd live).ne'
    have step := (((ht s hs).scomp s (label_step A d τ t s)).sub_const (P t (A t))).div_const
      ((scale d τ t)^3)
    rw [smul_eq_mul,show ∀ x : ℝ, scale d τ t*x/(scale d τ t)^3 = x/(scale d τ t)^2 by
      intro x; field_simp; ring] at step
    exact step
  · intro s _
    convert (hasDerivAt_id' s).add (((hasDerivAt_id' s).pow 3).const_mul β) using 1
    ring
  · simp

theorem normalized_state (hd : 0 < d) (hR : 0 < R)
    (der : ∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc (-R) R,
      HasDerivAt (U t) (V t (label A d τ t s)) (label A d τ t s))
    (column : TendstoUniformlyOn (fun t s => V t (label A d τ t s)) (fun _ => F)
      (𝓝[<] τ) (Icc (-R) R)) :
    TendstoUniformlyOn
      (fun t s => (scale d τ t)⁻¹ • (U t (label A d τ t s) - U t (A t)))
      (fun s => s • F) (𝓝[<] τ) (Icc (-R) R) := by
  refine uniform_primitive hR ?_ ?_ ?_ column
  · filter_upwards [der,self_mem_nhdsWithin] with t ht live
    intro s hs
    have step := (((ht s hs).scomp s (label_step A d τ t s)).sub_const (U t (A t))).const_smul
      (scale d τ t)⁻¹
    rw [inv_smul_smul₀ (positive hd live).ne'] at step
    exact step
  · intro s _
    simpa using (hasDerivAt_id' s).smul_const F
  · simp

#print axioms normalized_first
#print axioms normalized_spacing
#print axioms normalized_position
#print axioms normalized_state
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Zoom
end
