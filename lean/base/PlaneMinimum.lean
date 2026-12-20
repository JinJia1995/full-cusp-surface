import ConeBox

/-!
# The terminal minimum of the spacing in a plane simple wave

Write the characteristic map in the label a as ξ(a) + T w(ξ(a)).
At first compression the two lower order terms in the second
derivative of the spacing vanish. The remaining term contains three
factors of the derivative of the inverse label map.
-/
namespace Cusp.SimpleWave
open Filter Set
open scoped ContDiff Topology

/-- Bound the function on either side of its critical point by testing
the segment t ↦ t a on the fixed interval [0,1]. -/
theorem quadratic_minimum {j : ℝ → ℝ} (hj : ContDiff ℝ ∞ j)
    (h₀ : j 0 = 0) (h₁ : deriv j 0 = 0) (h₂ : 0 < deriv (deriv j) 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ a in 𝓝 (0 : ℝ), c * a^2 ≤ j a ∧ j a ≤ C * a^2 := by
  let D := deriv (deriv j) 0
  have hD : 0 < D := h₂
  obtain ⟨d₁,s₁⟩ := contDiff_infty_iff_deriv.mp hj
  obtain ⟨d₂,s₂⟩ := contDiff_infty_iff_deriv.mp s₁
  have near : ∀ᶠ x in 𝓝 (0 : ℝ), deriv (deriv j) x ∈ Ioo (D/2) (2*D) := by
    refine (s₂.continuous.tendsto 0).eventually (Ioo_mem_nhds ?_ ?_)
    · change D / 2 < D
      linarith only [hD]
    · change D < 2 * D
      linarith only [hD]
  obtain ⟨ε,hε,small⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨D/4,D,by positivity,hD,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with a ha
  let f := fun t : ℝ => j (t*a)
  let g := fun t : ℝ => deriv j (t*a) * a
  let k := fun t : ℝ => deriv (deriv j) (t*a) * a * a
  have line (t : ℝ) : HasDerivAt (fun s => s * a) a t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const a
  have df (t) : HasDerivAt f (g t) t :=
    (d₁ (t*a)).hasDerivAt.comp t (line t)
  have dg (t) : HasDerivAt g (k t) t := by
    have h : HasDerivAt (deriv j ∘ fun s => s * a) (deriv (deriv j) (t*a) * a) t :=
      (d₂ (t*a)).hasDerivAt.comp t (line t)
    exact h.mul_const a
  have bounds (t) (ht : t ∈ Ioo (0:ℝ) 1) :
      (D/2)*a^2 ≤ k t ∧ k t ≤ (2*D)*a^2 := by
    have hta : dist (t*a) 0 < ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ha
      rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2.le) ha
    have h := small hta
    unfold k
    rw [mul_assoc,← sq]
    exact ⟨mul_le_mul_of_nonneg_right h.1.le (sq_nonneg _),
      mul_le_mul_of_nonneg_right h.2.le (sq_nonneg _)⟩
  have upper := SquareRoot.taylor_upper (f := f) (g := g) (k := k)
    (M := (2*D)*a^2) zero_lt_one (fun t _ => df t) (fun t _ => dg t)
    (fun t ht => (bounds t ht).2)
  have lower := SquareRoot.taylor_upper (f := fun t => -f t) (g := fun t => -g t)
    (k := fun t => -k t) (M := -((D/2)*a^2)) zero_lt_one (fun t _ => (df t).neg)
    (fun t _ => (dg t).neg) (fun t ht => neg_le_neg (bounds t ht).1)
  simp only [f,g,one_mul,zero_mul,h₀,h₁] at upper lower
  constructor
  · linarith only [lower]
  · linarith only [upper]

variable {w ξ : ℝ → ℝ} {x₀ T : ℝ}

/-- The factor 1 + T w'(ξ(a)) vanishes to second order at a = 0.
Its product with ξ'(a) is precisely the terminal spacing. -/
theorem terminal_minimum (hw : ContDiff ℝ ∞ w) (hξ : ContDiff ℝ ∞ ξ)
    (hx : ξ 0 = x₀) (hp : 0 < deriv ξ 0) (hT : 0 < T)
    (hz : 1 + T * deriv w x₀ = 0) (hm : deriv (deriv w) x₀ = 0)
    (hc : 0 < deriv (deriv (deriv w)) x₀) :
    let j := fun a => deriv ξ a + T * deriv (w ∘ ξ) a
    j 0 = 0 ∧ deriv j 0 = 0 ∧
      deriv (deriv j) 0 = T * deriv (deriv (deriv w)) x₀ * (deriv ξ 0)^3 ∧
      0 < deriv (deriv j) 0 ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ a in 𝓝 (0 : ℝ), c*a^2 ≤ j a ∧ j a ≤ C*a^2 := by
  intro j
  obtain ⟨dw,sw⟩ := contDiff_infty_iff_deriv.mp hw
  obtain ⟨dw₂,sw₂⟩ := contDiff_infty_iff_deriv.mp sw
  have dw₃ := (contDiff_infty_iff_deriv.mp sw₂).1
  obtain ⟨dξ,sξ⟩ := contDiff_infty_iff_deriv.mp hξ
  obtain ⟨dξ₂,sξ₂⟩ := contDiff_infty_iff_deriv.mp sξ
  have dξ₃ := (contDiff_infty_iff_deriv.mp sξ₂).1
  let g := fun a => 1 + T * deriv w (ξ a)
  let g₁ := fun a => T * (deriv (deriv w) (ξ a) * deriv ξ a)
  have factor : j = fun a => g a * deriv ξ a := by
    funext a
    unfold j g
    rw [((dw (ξ a)).hasDerivAt.comp a (dξ a).hasDerivAt).deriv]
    ring
  have g₀ : g 0 = 0 := by simp only [g,hx,hz]
  have g₁₀ : g₁ 0 = 0 := by simp only [g₁,hx,hm,zero_mul,mul_zero]
  have dg (a) : HasDerivAt g (g₁ a) a :=
    (((dw₂ (ξ a)).hasDerivAt.comp a (dξ a).hasDerivAt).const_mul T).const_add 1
  have dg₁ : HasDerivAt g₁
      (T * (deriv (deriv (deriv w)) x₀ * deriv ξ 0 * deriv ξ 0)) 0 := by
    have hd := (((dw₃ (ξ 0)).hasDerivAt.comp 0 (dξ 0).hasDerivAt).mul
      (dξ₂ 0).hasDerivAt).const_mul T
    simpa only [Function.comp_def,hx,hm,zero_mul,add_zero] using hd
  have first : deriv j = fun a => g₁ a * deriv ξ a + g a * deriv (deriv ξ) a := by
    rw [factor]
    exact funext fun a => ((dg a).mul (dξ₂ a).hasDerivAt).deriv
  have h₀ : j 0 = 0 := by rw [factor]; simp only [g₀,zero_mul]
  have h₁ : deriv j 0 = 0 := by rw [first]; simp only [g₀,g₁₀,zero_mul,add_zero]
  have h₂ : deriv (deriv j) 0 = T * deriv (deriv (deriv w)) x₀ * (deriv ξ 0)^3 := by
    rw [first]
    have hd := (dg₁.mul (dξ₂ 0).hasDerivAt).add ((dg 0).mul (dξ₃ 0).hasDerivAt)
    refine hd.deriv.trans ?_
    rw [g₀,g₁₀]
    ring
  have pos : 0 < deriv (deriv j) 0 := h₂.symm ▸ mul_pos (mul_pos hT hc) (pow_pos hp 3)
  have hj : ContDiff ℝ ∞ j :=
    sξ.add (contDiff_const.mul (contDiff_infty_iff_deriv.mp (hw.comp hξ)).2)
  exact ⟨h₀,h₁,h₂,pos,quadratic_minimum hj h₀ h₁ pos⟩

/-- In the compression criterion, stationarity follows from minimality
and the terminal time is fixed by the minimum of the speed derivative. -/
theorem terminal_of_compression (hw : ContDiff ℝ ∞ w) (hξ : ContDiff ℝ ∞ ξ)
    (hx : ξ 0 = x₀) (hp : 0 < deriv ξ 0) (h : Plane.Compression w x₀) :
    let j := fun a => deriv ξ a + Plane.T w x₀ * deriv (w ∘ ξ) a
    j 0 = 0 ∧ deriv j 0 = 0 ∧
      deriv (deriv j) 0 = Plane.T w x₀ * deriv (deriv (deriv w)) x₀ * (deriv ξ 0)^3 ∧
      0 < deriv (deriv j) 0 ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ a in 𝓝 (0 : ℝ), c*a^2 ≤ j a ∧ j a ≤ C*a^2 := by
  have hz := h.terminal_zero
  rw [h.spacing] at hz
  exact terminal_minimum hw hξ hx hp h.time_pos hz h.stationary h.cubic

end Cusp.SimpleWave
