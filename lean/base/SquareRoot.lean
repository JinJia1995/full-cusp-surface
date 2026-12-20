import Cusp
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The square root bound for spatial derivatives of J

In Section 7 the segment test is applied to the full spacing J on a
periodic lift. Two applications of the mean value theorem below give
the Taylor estimate on that segment. The bounds use no lower bound for
the spacing in the interior. The positive minimum μ enters in Section 10
when comparing √J with J and exchanging a space derivative for time.
-/

namespace Cusp.SquareRoot
open Set Metric
open scoped InnerProductSpace

section Segment

variable {f g k : ℝ → ℝ} {l M : ℝ}

/-- Upper Taylor bound on the segment from 0 to l. The first application
of the mean value theorem is to the quadratic remainder. The second is to
the first derivative between 0 and the point obtained in the first step. -/
theorem taylor_upper (hl : 0 < l)
    (hf : ∀ t ∈ Icc 0 l, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 l, HasDerivAt g (k t) t)
    (hk : ∀ t ∈ Ioo 0 l, k t ≤ M) :
    f l ≤ f 0 + l * g 0 + M / 2 * l ^ 2 := by
  let R (t : ℝ) := f t - t * g 0 - M / 2 * t ^ 2
  let dR (t : ℝ) := g t - g 0 - M * t
  have hR (t : ℝ) (ht : t ∈ Icc 0 l) : HasDerivAt R (dR t) t := by
    have hd := ((hf t ht).sub ((hasDerivAt_id' t).mul_const (g 0))).sub
      (((hasDerivAt_id' t).pow 2).const_mul (M / 2))
    convert hd using 1
    dsimp [dR]
    norm_num
    ring
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope R dR hl
    (HasDerivAt.continuousOn hR) (fun t ht => hR t (Ioo_subset_Icc_self ht))
  have hsub : Icc 0 s ⊆ Icc 0 l := Icc_subset_Icc_right hs.2.le
  obtain ⟨u, hu, he'⟩ := exists_hasDerivAt_eq_slope g k hs.1
    ((HasDerivAt.continuousOn hg).mono hsub)
    (fun t ht => hg t (hsub (Ioo_subset_Icc_self ht)))
  rw [sub_zero] at he he'
  have hg' := (div_le_iff₀ hs.1).mp
    (he'.symm.trans_le (hk u ⟨hu.1, hu.2.trans hs.2⟩))
  have hr : dR s ≤ 0 := sub_nonpos.mpr hg'
  have h := (div_le_iff₀ hl).mp (he.symm.trans_le hr)
  dsimp [R] at h
  linarith only [h]

theorem taylor_bound (hl : 0 < l)
    (hf : ∀ t ∈ Icc 0 l, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 l, HasDerivAt g (k t) t)
    (hk : ∀ t ∈ Ioo 0 l, |k t| ≤ M) :
    |f l - f 0 - l * g 0| ≤ M / 2 * l ^ 2 := by
  have h₁ := taylor_upper hl hf hg (fun t ht => (le_abs_self _).trans (hk t ht))
  have h₂ := taylor_upper (f := fun t => -f t) (g := fun t => -g t)
    (k := fun t => -k t) hl (fun t ht => (hf t ht).neg)
    (fun t ht => (hg t ht).neg) (fun t ht => (neg_le_abs _).trans (hk t ht))
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

end Segment

section Spatial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {J : E → ℝ} {D : E → E →L[ℝ] ℝ}
    {H : E → E →L[ℝ] E →L[ℝ] ℝ} {L M B c : ℝ}

/-- On the interior of the strip the periodic lift contains a whole
closed ball of radius L. The Hessian is bounded there in operator norm. -/
structure Interior (x : E) (J : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (H : E → E →L[ℝ] E →L[ℝ] ℝ) (L M : ℝ) : Prop where
  nonneg : ∀ y ∈ closedBall x L, 0 ≤ J y
  first : ∀ y ∈ closedBall x L, HasFDerivAt J (D y) y
  second : ∀ y ∈ closedBall x L, HasFDerivAt D (H y) y
  bound : ∀ y ∈ closedBall x L, ‖H y‖ ≤ M

/-- Restrict the actual Fréchet derivatives to a straight line. -/
theorem Interior.taylor (h : Interior x J D H L M) {v : E} (hv : ‖v‖ = 1)
    {l : ℝ} (hl : 0 < l) (hlL : l ≤ L) :
    0 ≤ J (x + l • v) ∧ |J (x + l • v) - J x - l * D x v| ≤ M / 2 * l ^ 2 := by
  let p (u : ℝ) := x + u • v
  have hp (u : ℝ) : HasDerivAt p v u := by
    simpa only [one_smul] using ((hasDerivAt_id' u).smul_const v).const_add x
  have hm (u : ℝ) (hu : u ∈ Icc 0 l) : p u ∈ closedBall x L := by
    dsimp [p]
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact hu.2.trans hlL
  have hf (u : ℝ) (hu : u ∈ Icc 0 l) :
      HasDerivAt (fun t => J (p t)) (D (p u) v) u :=
    (h.first _ (hm u hu)).comp_hasDerivAt u (hp u)
  have hg (u : ℝ) (hu : u ∈ Icc 0 l) :
      HasDerivAt (fun t => D (p t) v) (H (p u) v v) u := by
    have hu' := (h.second _ (hm u hu)).comp_hasDerivAt u (hp u)
    simpa only [map_zero, add_zero] using hu'.clm_apply (hasDerivAt_const u v)
  have hk (u : ℝ) (hu : u ∈ Ioo 0 l) : |H (p u) v v| ≤ M := by
    rw [← Real.norm_eq_abs]
    have ha := (H (p u) v).le_opNorm v
    have hb := (H (p u)).le_opNorm v
    rw [hv, mul_one] at ha hb
    exact ha.trans (hb.trans (h.bound _ (hm u (Ioo_subset_Icc_self hu))))
  refine ⟨h.nonneg _ (hm l ⟨hl.le, le_rfl⟩), ?_⟩
  simpa [p] using taylor_bound hl hf hg hk

/-- Take the length √J in either direction. No gradient maximizer is
required in the ambient normed space. -/
theorem Interior.short_step (h : Interior x J D H L M)
    (hj : 0 < J x) (hs : Real.sqrt (J x) ≤ L) {v : E} (hv : ‖v‖ = 1) :
    -D x v ≤ (1 + M / 2) * Real.sqrt (J x) := by
  have hp : 0 < Real.sqrt (J x) := Real.sqrt_pos.mpr hj
  obtain ⟨hn, ht⟩ := h.taylor hv hp hs
  apply le_of_mul_le_mul_left _ hp
  have hu := (abs_le.mp ht).2
  have he := Real.sq_sqrt hj.le
  linarith only [hn, hu, he]

theorem Interior.small_spacing (h : Interior x J D H L M)
    (hL : 0 < L) (hM : 0 ≤ M) (hs : Real.sqrt (J x) ≤ L) :
    ‖D x‖ ≤ (1 + M / 2) * Real.sqrt (J x) := by
  rcases (h.nonneg x (mem_closedBall_self hL.le)).eq_or_lt with hz | hj
  · have hm : IsLocalMin J x := by
      filter_upwards [closedBall_mem_nhds x hL] with y hy
      exact hz ▸ h.nonneg y hy
    rw [hm.hasFDerivAt_eq_zero (h.first x (mem_closedBall_self hL.le)), norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  rw [Real.norm_eq_abs]
  have h₁ := h.short_step hj hs hv
  have h₂ := h.short_step hj hs (v := -v) (by rw [norm_neg, hv])
  rw [map_neg, neg_neg] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₁, h₂⟩


/-- The three constants correspond to a short interior step, an interior
point where √J exceeds L, and the collars where J ≥ c. -/
noncomputable def coefficient (L M B c : ℝ) : ℝ :=
  max (1 + M / 2) (max (B / L) (B / Real.sqrt c))

theorem coefficient_nonneg (L B c : ℝ) (hM : 0 ≤ M) :
    0 ≤ coefficient L M B c :=
  le_trans (by positivity : 0 ≤ 1 + M / 2) (le_max_left _ _)

/-- Bound the entire spatial differential. At a collar point the only
hypotheses needed are the first derivative bound and positivity of J
with a fixed lower bound. -/
theorem spatial_bound (hL : 0 < L) (hM : 0 ≤ M) (hc : 0 < c)
    (hb : ‖D x‖ ≤ B) (h : Interior x J D H L M ∨ c ≤ J x) :
    ‖D x‖ ≤ coefficient L M B c * Real.sqrt (J x) := by
  have hmax : max (B / L) (B / Real.sqrt c) ≤ coefficient L M B c :=
    le_max_right _ _
  rcases h with hi | hcol
  · rcases le_total (Real.sqrt (J x)) L with hs | hs
    · exact (hi.small_spacing hL hM hs).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · calc
        ‖D x‖ ≤ B := hb
        _ = (B / L) * L := (div_mul_cancel₀ B hL.ne').symm
        _ ≤ _ := mul_le_mul ((le_max_left _ _).trans hmax) hs hL.le
          (coefficient_nonneg _ _ _ hM)
  · have hc' := Real.sqrt_pos.mpr hc
    calc
      ‖D x‖ ≤ B := hb
      _ = (B / Real.sqrt c) * Real.sqrt c := (div_mul_cancel₀ B hc'.ne').symm
      _ ≤ _ := mul_le_mul ((le_max_right _ _).trans hmax)
        (Real.sqrt_le_sqrt hcol) hc'.le (coefficient_nonneg _ _ _ hM)

/-- Apply the bound in any direction of norm at most one, for example
a label or transverse coordinate vector on the lifted strip. -/
theorem directional_bound {v : E} {C : ℝ} (hv : ‖v‖ ≤ 1)
    (h : ‖D x‖ ≤ C * Real.sqrt (J x)) : |D x v| ≤ C * Real.sqrt (J x) := by
  rw [← Real.norm_eq_abs]
  exact ((D x).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans h)

/-- Work on the lifted strip |a| ≤ r with a coordinate of Lipschitz
constant one. For |a(x)| ≤ r₃ the segment stays inside the strip.
Else the lower bound on the collars suffices. -/
theorem lifted_strip {a : E → ℝ} {r r₃ : ℝ}
    (ha : ∀ y, |a y - a x| ≤ dist y x) (hx : |a x| ≤ r)
    (hL : 0 < L) (hr : r₃ + L ≤ r) (hM : 0 ≤ M) (hc : 0 < c)
    (hJ : ∀ y, |a y| ≤ r → 0 ≤ J y)
    (hD : ∀ y, |a y| ≤ r → HasFDerivAt J (D y) y)
    (hH : ∀ y, |a y| ≤ r → HasFDerivAt D (H y) y)
    (hB : ∀ y, |a y| ≤ r → ‖D y‖ ≤ B)
    (h₂ : ∀ y, |a y| ≤ r → ‖H y‖ ≤ M)
    (hcol : ∀ y, r₃ ≤ |a y| → |a y| ≤ r → c ≤ J y) :
    ‖D x‖ ≤ coefficient L M B c * Real.sqrt (J x) := by
  apply spatial_bound (H := H) hL hM hc (hB x hx)
  rcases le_total (|a x|) r₃ with h | h
  · have hinside (y : E) (hy : y ∈ closedBall x L) : |a y| ≤ r := by
      have h₁ := (ha y).trans (mem_closedBall.mp hy)
      calc
        |a y| = |a x + (a y - a x)| := by rw [add_comm (a x), sub_add_cancel]
        _ ≤ |a x| + |a y - a x| := abs_add_le _ _
        _ ≤ r := (add_le_add h h₁).trans hr
    exact Or.inl ⟨fun y hy => hJ y (hinside y hy), fun y hy => hD y (hinside y hy),
      fun y hy => hH y (hinside y hy), fun y hy => h₂ y (hinside y hy)⟩
  · exact Or.inr (hcol x h hx)

end Spatial

/-- In a real inner product space this is the gradient estimate in the
paper. The vector g represents the differential at the chosen point. -/
theorem gradient_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x g : E} {J : E → ℝ} {D : E → E →L[ℝ] ℝ}
    {H : E → E →L[ℝ] E →L[ℝ] ℝ} {L M B c : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hc : 0 < c) (hb : ‖D x‖ ≤ B)
    (h : Interior x J D H L M ∨ c ≤ J x) (hg : ∀ v, D x v = ⟪g, v⟫_ℝ) :
    ‖g‖ ≤ coefficient L M B c * Real.sqrt (J x) := by
  apply le_trans _ (spatial_bound hL hM hc hb h)
  by_cases hz : g = 0
  · rw [hz, norm_zero]
    exact norm_nonneg _
  have he := (D x).le_opNorm g
  rw [hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq] at he
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr hz)

section Applications

open Weights
variable {μ J C : ℝ}

/-- Only one half power of μ is needed to replace √J with J. -/
theorem sqrt_to_spacing (hμ : 0 < μ) (hj : μ ≤ J) :
    Real.sqrt J ≤ μ ^ (-1/2 : ℝ) * J := by
  rw [show (-1/2 : ℝ) = -(1/2 : ℝ) by norm_num,
    Real.rpow_neg hμ.le, ← Real.sqrt_eq_rpow, ← div_eq_inv_mul]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hμ)).mpr
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hj) (Real.sqrt_nonneg J)).trans_eq
    (Real.mul_self_sqrt (hμ.le.trans hj))

/-- The transverse drift in Section 10. Here d is the vector of transport
coefficients, and G lists the transverse derivatives of the full J. -/
theorem transverse_drift {ι : Type*} (s : Finset ι) (d G : ι → ℝ)
    {K : ℝ} (hμ : 0 < μ) (hj : μ ≤ J) (hc : 0 ≤ C)
    (hd : (∑ i ∈ s, |d i|) ≤ K) (hg : ∀ i ∈ s, |G i| ≤ C * Real.sqrt J) :
    |∑ i ∈ s, d i * G i| ≤ K * C * μ ^ (-1/2 : ℝ) * J := by
  have hk : 0 ≤ K := (Finset.sum_nonneg (fun i _ => abs_nonneg (d i))).trans hd
  calc
    _ ≤ ∑ i ∈ s, |d i * G i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |d i| * (C * Real.sqrt J) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hg i hi) (abs_nonneg _)
    _ ≤ K * (C * Real.sqrt J) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ K * (C * (μ ^ (-1/2 : ℝ) * J)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqrt_to_spacing hμ hj) hc) hk
    _ = _ := by ring

/-- Replacing a spatial derivative by a time derivative costs at most
three tenths of a power even when one exponent is truncated to zero. -/
theorem shift_weight (s n p : ℝ) (hμ : 0 < μ) (h1 : μ ≤ 1) :
    ρ μ s n p ≤ μ ^ (-3/10 : ℝ) * ρ μ s n (p+1) := by
  unfold ρ
  rw [← Real.rpow_add hμ]
  exact Real.rpow_le_rpow_of_exponent_ge hμ h1 (by linarith only [(exchange_cost s n p).2])

/-- Pointwise bound for a summand of the source H in Section 10.
The factor √J stays with the state derivative of index γ. -/
theorem weighted_source {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s n p : ℝ) (v : V) {G : ℝ}
    (hμ : 0 < μ) (h1 : μ ≤ 1) (hg : |G| ≤ C * Real.sqrt J) :
    ρ μ s n p * ‖G • v‖ ≤
      C * μ ^ (-3/10 : ℝ) * (ρ μ s n (p+1) * ‖Real.sqrt J • v‖) := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg J)]
  calc
    _ ≤ (μ ^ (-3/10 : ℝ) * ρ μ s n (p+1)) * (C * Real.sqrt J * ‖v‖) := by
      refine mul_le_mul (shift_weight s n p hμ h1)
        (mul_le_mul_of_nonneg_right hg (norm_nonneg _)) (by positivity) ?_
      unfold ρ
      positivity
    _ = _ := by ring


/-- The whole sum H, with its sign and multiplicities. This also covers
the empty sum at the undifferentiated index. -/
theorem weighted_source_sum {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s n p : ℝ) (S : Finset ι) (α : ι → ℕ) (G : ι → ℝ) (v : ι → V)
    (hμ : 0 < μ) (h1 : μ ≤ 1) (hg : ∀ i ∈ S, |G i| ≤ C * Real.sqrt J) :
    ρ μ s n p * ‖-(∑ i ∈ S, (α i : ℝ) • (G i • v i))‖ ≤
      C * μ ^ (-3/10 : ℝ) * ∑ i ∈ S, (α i : ℝ) *
        (ρ μ s n (p+1) * ‖Real.sqrt J • v i‖) := by
  rw [norm_neg]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (show 0 ≤ ρ μ s n p from Real.rpow_nonneg hμ.le _))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    mul_left_comm (ρ μ s n p), mul_left_comm (C * μ ^ (-3/10 : ℝ))]
  exact mul_le_mul_of_nonneg_left (weighted_source s n p (v i) hμ h1 (hg i hi))
    (Nat.cast_nonneg _)

end Applications

end Cusp.SquareRoot
