import MHDFourCusp.EndpointOrder

/-!
# Leading limits and the two translations of the four physical events

The uniform bounds pass to the limit independently of how the regular
regions and solutions vary with ε. We distinguish the translation in
the moving frame of a family from the translation of its position
at the predicted time.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.PlaneEndpoint
open Set Filter Topology Family Linearized PlaneEquations
noncomputable section

variable {C : Family → ℝ} {T l p : ℝ → Family → ℝ} {i j : Family}

private theorem small_error {f : ℝ → ℝ} {c B : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), |f ε - c| ≤ B*ε) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 c) := by
  have ht : Tendsto (fun ε : ℝ => B*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h₀.const_mul B
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (h.mono fun ε he => by rwa [Real.dist_eq]) ht

private theorem large_gap :
    Tendsto (fun ε => gap/ε) (𝓝[>] (0:ℝ)) atTop := by
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop gap_pos

/-- The two translated positions have different limiting constants:
the physical time has its own translation σ. -/
structure Limits (T l p : ℝ → Family → ℝ) : Prop where
  time : ∀ i, Tendsto (fun ε => ε*T ε i) (𝓝[>] (0:ℝ)) (𝓝 i.τ)
  position : ∀ i, Tendsto (fun ε => ε*p ε i) (𝓝[>] (0:ℝ)) (𝓝 i.location)
  label : ∀ i, Tendsto (fun ε => l ε i) (𝓝[>] (0:ℝ)) (𝓝 (firstLabel i))
  time_shift : ∀ i, Tendsto (fun ε => T ε i - i.τ/ε) (𝓝[>] (0:ℝ)) (𝓝 (timingData i).σ)
  translation : ∀ i, Tendsto (fun ε => p ε i - i.location/ε) (𝓝[>] (0:ℝ)) (𝓝 (offset i))
  moving : ∀ i, Tendsto (fun ε => p ε i - i.c*T ε i) (𝓝[>] (0:ℝ)) (𝓝 (timingData i).ξ)
  shift : ∀ i, Tendsto (fun ε => (l ε i - firstLabel i)/ε) (𝓝[>] (0:ℝ))
    (𝓝 (timingData i).β)
  diverges : ∀ i, Tendsto (fun ε => T ε i) (𝓝[>] (0:ℝ)) atTop
  delay : ∀ i j, i < j → Tendsto (fun ε => T ε i - T ε j) (𝓝[>] (0:ℝ)) atTop
  spacelike : ∀ i j, i < j →
    Tendsto (fun ε => p ε j - p ε i - 2*(T ε i - T ε j)) (𝓝[>] (0:ℝ)) atTop

theorem limits (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), Four ε C (T ε) (l ε) (p ε)) :
    Limits T l p := by
  constructor
  · exact fun i => small_error (h.mono fun _ e => (e.close i).scaled_time)
  · exact fun i => small_error (h.mono fun _ e => (e.close i).scaled_position)
  · exact fun i => small_error (h.mono fun _ e => (e.close i).label)
  · intro i
    apply small_error (B := budget C)
    filter_upwards [h] with ε he
    rw [sub_sub]
    exact (he.close i).time
  · intro i
    apply small_error (B := budget C)
    filter_upwards [h] with ε he
    rw [sub_sub]
    exact (he.close i).position
  · intro i
    apply small_error (B := budget C)
    filter_upwards [h] with ε he
    rw [sub_sub]
    exact (he.close i).moving
  · intro i
    apply small_error (B := budget C)
    filter_upwards [h] with ε he
    have hp := he.separation.positive
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
    rw [sub_sub,mul_assoc,←pow_two]
    exact (he.close i).shift
  · intro i
    exact tendsto_atTop_mono' _ (h.mono fun _ e => (e.separation.start i).le) large_gap
  · intro i j hij
    exact tendsto_atTop_mono' _ (h.mono fun _ e => (e.separation.delay i j hij).le) large_gap
  · intro i j hij
    refine tendsto_atTop_mono' _ ?_ large_gap
    filter_upwards [h] with ε he
    exact le_sub_iff_add_le'.mpr (he.separation.space i j hij).le

theorem Limits.velocity (h : Limits T l p) (i : Family) :
    Tendsto (fun ε => p ε i / T ε i) (𝓝[>] (0:ℝ)) (𝓝 i.c) := by
  have hh := (h.position i).div (h.time i) i.τ_pos.ne'
  rw [location,mul_div_cancel_right₀ _ i.τ_pos.ne'] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact mul_div_mul_left _ _ (ne_of_gt he)

theorem Limits.delay_scaled (h : Limits T l p) (i j : Family) :
    Tendsto (fun ε => ε*(T ε i - T ε j)) (𝓝[>] (0:ℝ)) (𝓝 (i.τ-j.τ)) :=
  ((h.time i).sub (h.time j)).congr (fun ε => (mul_sub ε _ _).symm)

theorem Limits.space_scaled (h : Limits T l p) (i j : Family) :
    Tendsto (fun ε => ε*(p ε j - p ε i - 2*(T ε i - T ε j))) (𝓝[>] (0:ℝ))
      (𝓝 (j.location-i.location-2*(i.τ-j.τ))) :=
  (((h.position j).sub (h.position i)).sub ((h.delay_scaled i j).const_mul 2)).congr
    (fun ε => by ring)

/-- The solution and its domain may vary with the amplitude. The
choice of endpoint witnesses need not be continuous in that parameter. -/
theorem formation_limits {b D δ r : ℝ} {S : Set ℝ}
    {R : ℝ → Family → Set Point} {U : ℝ → Family → Field} {X : ℝ → Family → Scalar}
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i,
      Formation i b D δ r ε (T ε i) (C i) S (R ε i) (U ε i) (X ε i)) :
    ∃ l p : ℝ → Family → ℝ, Limits T l p ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), Four ε C (T ε) (l ε) (p ε) ∧
        ∀ i, Hit i b δ r ε (T ε i) (C i) (U ε i) (X ε i) (l ε i) (p ε i) := by
  let P := fun ε (q : (Family → ℝ) × (Family → ℝ)) =>
    Four ε C (T ε) q.1 q.2 ∧
      ∀ i, Hit i b δ r ε (T ε i) (C i) (U ε i) (X ε i) (q.1 i) (q.2 i)
  let q := fun ε => Classical.epsilon (P ε)
  have hq : ∀ᶠ ε in 𝓝[>] (0:ℝ), P ε (q ε) := by
    filter_upwards [h,four_formations C] with ε hf he
    obtain ⟨l,p,hh⟩ := he b D δ r S (T ε) (R ε) (U ε) (X ε) hf
    exact Classical.epsilon_spec (p := P ε) ⟨(l,p),hh⟩
  exact ⟨fun ε => (q ε).1,fun ε => (q ε).2,limits (C := C) (hq.mono fun _ he => he.1),hq⟩

end
end MHDFourCusp.MHD.PlaneEndpoint
