import Cusp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact


/-!
# The minimum spacing on a compact label space

The label attaining the minimum can change. A compactness argument excludes
labels with slow compression from the difference quotients on the right.
Only continuity of the two functions J and D on the regular time slab
(with continuous extensions in time) and the identity J_t = D are needed.
-/

namespace Cusp.Spacing
open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {a b t c : ℝ} {J D : ℝ → X → ℝ} {μ : ℝ → ℝ}

/-- The minimum is taken at each time. No choice of a continuous minimizer
is included in the hypotheses. -/
structure Slab (J D : ℝ → X → ℝ) (μ : ℝ → ℝ) (a b : ℝ) : Prop where
  joint : Continuous (fun z : ℝ × X => J z.1 z.2)
  speed : Continuous (fun z : ℝ × X => D z.1 z.2)
  deriv : ∀ u ∈ Ico a b, ∀ x, HasDerivAt (fun v => J v x) (D u x) u
  least : ∀ u ∈ Icc a b, IsLeast (range (J u)) (μ u)

theorem continuous_min (h : Slab J D μ a b) : ContinuousOn μ (Icc a b) := by
  intro u hu
  obtain ⟨x,hx⟩ := (h.least u hu).1
  apply tendsto_order.2
  constructor
  · intro k hk
    have he : ∀ᶠ v in 𝓝 u, ∀ y ∈ (univ : Set X), k < J v y := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro y _
      exact (h.joint.tendsto (u,y)).eventually
        (lt_mem_nhds (hk.trans_le ((h.least u hu).2 ⟨y,rfl⟩)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with v hv hv'
    obtain ⟨y,hy⟩ := (h.least v hv').1
    exact hy ▸ hv y (mem_univ _)
  · intro k hk
    have hJ : Continuous (fun v => J v x) :=
      h.joint.comp (continuous_id.prodMk continuous_const)
    have he : ∀ᶠ v in 𝓝 u, J v x < k :=
      (hJ.tendsto u).eventually (gt_mem_nhds (hx.trans_lt hk))
    filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with v hv hv'
    exact ((h.least v hv').2 ⟨x,rfl⟩).trans_lt hv

theorem active_min (h : Slab J D μ a b) (ht : t ∈ Icc a b) :
    ∃ x, J t x = μ t ∧ ∀ y, J t y = μ t → D t x ≤ D t y := by
  have hJ : Continuous (J t) := h.joint.comp (continuous_const.prodMk continuous_id)
  have hD : Continuous (D t) := h.speed.comp (continuous_const.prodMk continuous_id)
  have hs : IsCompact {x | J t x = μ t} :=
    (isClosed_eq hJ continuous_const).isCompact
  obtain ⟨y,hy⟩ := (h.least t ht).1
  obtain ⟨x,hx,hmin⟩ := hs.exists_isMinOn ⟨y,hy⟩ hD.continuousOn
  exact ⟨x,hx,fun _ hz => hmin hz⟩

/-- For every k strictly below the minimum active speed, a minimizer at s
has speed greater than k throughout [t,s] if s is sufficiently close to t.
The two time arguments vary independently in the compactness argument. -/
theorem speed_near (h : Slab J D μ a b) (ht0 : t ∈ Ico a b) {k : ℝ}
    (hk : ∀ y, J t y = μ t → k < D t y) :
    ∀ᶠ s in 𝓝[>] t, ∀ y, J s y = μ s → ∀ u ∈ Ioo t s, k < D u y := by
  have ht := Ico_subset_Icc_self ht0
  have htb := ht0.2
  obtain ⟨x,hx⟩ := (h.least t ht).1
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,t), ∀ y ∈ (univ : Set X),
      k < D p.2 y ∨ J p.1 x < J p.1 y := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    rcases ((h.least t ht).2 (show J t y ∈ range (J t) from ⟨y,rfl⟩)).eq_or_lt with hy|hy
    · have hd : Continuous (fun z : (ℝ × ℝ) × X => D z.1.2 z.2) :=
        h.speed.comp (continuous_fst.snd.prodMk continuous_snd)
      exact ((hd.tendsto ((t,t),y)).eventually
        (lt_mem_nhds (hk y hy.symm))).mono fun _ hv => Or.inl hv
    · have hgap : Continuous (fun z : (ℝ × ℝ) × X => J z.1.1 z.2 - J z.1.1 x) :=
        (h.joint.comp (continuous_fst.fst.prodMk continuous_snd)).sub
          (h.joint.comp (continuous_fst.fst.prodMk continuous_const))
      have sign : 0 < J t y - J t x := sub_pos.mpr (hx.trans_lt hy)
      exact ((hgap.tendsto ((t,t),y)).eventually
        (lt_mem_nhds sign)).mono fun _ hv => Or.inr (sub_pos.mp hv)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [Ioo_mem_nhdsGT (lt_min htb (lt_add_of_pos_right t hr))] with s hs
  intro y hy u hu
  have hp : (s,u) ∈ Metric.ball (t,t) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr hs.1), abs_of_pos (sub_pos.mpr hu.1)]
    exact ⟨by linarith [(lt_min_iff.mp hs.2).2], by linarith [(lt_min_iff.mp hs.2).2, hu.2]⟩
  have hmin : μ s ≤ J s x :=
    (h.least s ⟨ht.1.trans hs.1.le,(lt_min_iff.mp hs.2).1.le⟩).2 ⟨x,rfl⟩
  exact (hr' hp y (mem_univ _)).resolve_right (not_lt.mpr (hy.trans_le hmin))

/-- Right derivative of a minimum, including a tie between different labels. -/
theorem minimum_right_derivative (h : Slab J D μ a b) (ht : t ∈ Ico a b) :
    ∃ x, J t x = μ t ∧ (∀ y, J t y = μ t → D t x ≤ D t y) ∧
      HasDerivWithinAt μ (D t x) (Ici t) t := by
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨x,hx,hbest⟩ := active_min h ht'
  refine ⟨x,hx,hbest,?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_diff_left]
  apply tendsto_order.2
  constructor
  · intro k hk
    have hslope := speed_near h ht (fun y hy => hk.trans_le (hbest y hy))
    filter_upwards [Ioo_mem_nhdsGT ht.2, hslope] with s hs hs'
    obtain ⟨y,hy⟩ := (h.least s ⟨ht.1.trans hs.1.le,hs.2.le⟩).1
    have hJ : Continuous (fun v => J v y) :=
      h.joint.comp (continuous_id.prodMk continuous_const)
    obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope (fun v => J v y)
      (fun v => D v y) hs.1 hJ.continuousOn
      (fun z hz => h.deriv z ⟨ht.1.trans hz.1.le,hz.2.trans hs.2⟩ y)
    have hk' := hs' y hy u hu
    change D u y = (J s y - J t y) / (s-t) at hu'
    rw [hu', hy] at hk'
    rw [slope_def_field]
    exact hk'.trans_le (div_le_div_of_nonneg_right
      (sub_le_sub_left ((h.least t ht').2 ⟨y,rfl⟩) _) (sub_nonneg.mpr hs.1.le))
  · intro k hk
    have hd : HasDerivWithinAt (fun v => J v x) (D t x) (Ici t) t :=
      (h.deriv t ht x).hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_diff_left] at hd
    filter_upwards [Ioo_mem_nhdsGT ht.2, hd.eventually (gt_mem_nhds hk)] with s hs hlt
    rw [slope_def_field] at hlt ⊢
    have hmin : μ s ≤ J s x := (h.least s ⟨ht.1.trans hs.1.le,hs.2.le⟩).2 ⟨x,rfl⟩
    apply lt_of_le_of_lt _ hlt
    change (μ s - μ t) / (s-t) ≤ (J s x - J t x) / (s-t)
    rw [hx]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hmin _) (sub_nonneg.mpr hs.1.le)

/-- Obtain the hypotheses of the energy comparison on every positive slab. -/
theorem clock (h : Slab J D μ a b) (hab : a ≤ b) (hc : 0 < c)
    (hinit : μ a ≤ 1) (hpos : ∀ u ∈ Icc a b, ∀ x, 0 < J u x)
    (hfall : ∀ u ∈ Ico a b, ∀ x, D u x ≤ -c) : Time.Clock μ a b c := by
  refine ⟨hab, hc, continuous_min h, ?_, hinit, ?_⟩
  · intro u hu
    obtain ⟨x,hx⟩ := (h.least u hu).1
    exact (hpos u hu x).trans_eq hx
  · intro u hu
    obtain ⟨x,_,_,hd⟩ := minimum_right_derivative h hu
    exact ⟨_,hd,hfall u hu x⟩

end Cusp.Spacing


/-!
# Differentiation of the highest order energy in Section 9

For a finite family of unweighted energies U i, the energy at index i is
μ^(2β i) U i. We differentiate from the right because μ is a spatial minimum.
The estimate on the sum of the terms involving U' is the analytic input.
The exponents β i are arbitrary real constants throughout.
-/

open Set

namespace Cusp.Differentiation

/-- The derivative of the squared weight, expressed using the compression rate. -/
theorem weight_right {μ : ℝ → ℝ} {t μ' : ℝ} (β : ℝ)
    (hm : 0 < μ t) (hd : HasDerivWithinAt μ μ' (Ici t) t) :
    HasDerivWithinAt (fun x => μ x ^ (2 * β))
      (-2 * β * (-μ' / μ t) * μ t ^ (2 * β)) (Ici t) t := by
  have hp : HasDerivWithinAt (fun x => μ x ^ (2 * β))
      (μ' * (2 * β) * μ t ^ (2 * β - 1)) (Ici t) t :=
    hd.rpow_const (Or.inl hm.ne')
  have heq : μ' * (2 * β) * μ t ^ (2 * β - 1) =
      -2 * β * (-μ' / μ t) * μ t ^ (2 * β) := by
    rw [Real.rpow_sub hm, Real.rpow_one]
    ring
  rwa [heq] at hp

/-- The loss with coefficient Cloc can be measured in units of the compression
rate with the same constant Cstar = Cloc / (2*c) at every index. -/
theorem local_rate {m c μ' Cloc : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hL : 0 ≤ Cloc) (hr : c ≤ -μ') :
    Cloc / m ≤ 2 * (Cloc / (2 * c)) * (-μ' / m) := by
  have h2c : 0 < 2 * c := by linarith
  calc
    Cloc / m = (Cloc / (2 * c) * (2 * c)) / m := by rw [div_mul_cancel₀ _ h2c.ne']
    _ = 2 * (Cloc / (2 * c)) * (c / m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hm.le)
      (mul_nonneg (by linarith) (div_nonneg hL h2c.le))

variable {ι : Type*} {μ : ℝ → ℝ} {t μ' : ℝ}

/-- The product rule separates the derivative of the weight from that of U i.
Only the indices present in the sum need right derivatives. -/
theorem weighted_sum_right (S : Finset ι) (β : ι → ℝ) (U : ι → ℝ → ℝ) (U' : ι → ℝ)
    (hm : 0 < μ t) (hd : HasDerivWithinAt μ μ' (Ici t) t)
    (hD : ∀ i ∈ S, HasDerivWithinAt (U i) (U' i) (Ici t) t) :
    HasDerivWithinAt (fun x => ∑ i ∈ S, μ x ^ (2 * β i) * U i x)
      (∑ i ∈ S, (-2 * β i * (-μ' / μ t) * (μ t ^ (2 * β i) * U i t)
        + μ t ^ (2 * β i) * U' i)) (Ici t) t := by
  apply HasDerivWithinAt.sum (A := fun i x => μ x ^ (2 * β i) * U i x)
  intro i hi
  simpa only [mul_assoc] using (weight_right (β i) hm hd).mul (hD i hi)

/-- Section 9, the highest order differential inequality before absorption.
The remainder is charged once for the whole sum. It can include both the
integrable error and the collar contribution. -/
theorem top_estimate (S : Finset ι) (β p : ι → ℝ) (U : ι → ℝ → ℝ) (U' : ι → ℝ)
    {c Cloc rem : ℝ} (hm : 0 < μ t) (hd : HasDerivWithinAt μ μ' (Ici t) t)
    (hD : ∀ i ∈ S, HasDerivWithinAt (U i) (U' i) (Ici t) t)
    (hU : ∀ i ∈ S, 0 ≤ U i t) (hc : 0 < c) (hL : 0 ≤ Cloc) (hr : c ≤ -μ')
    (hraw : (∑ i ∈ S, μ t ^ (2 * β i) * U' i) ≤
      (∑ i ∈ S, (2 * (1 + 1/20) * p i * (-μ' / μ t) + Cloc / μ t) *
        (μ t ^ (2 * β i) * U i t)) + rem) :
    ∃ E' : ℝ, HasDerivWithinAt (fun x => ∑ i ∈ S, μ x ^ (2 * β i) * U i x) E' (Ici t) t ∧
      E' ≤ -2 * (-μ' / μ t) *
        (∑ i ∈ S, (β i - (1 + 1/20) * p i - Cloc / (2 * c)) *
          (μ t ^ (2 * β i) * U i t)) + rem := by
  refine ⟨_, weighted_sum_right S β U U' hm hd hD, ?_⟩
  rw [Finset.sum_add_distrib]
  refine (add_le_add le_rfl hraw).trans ?_
  rw [← add_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum ?_) le_rfl
  intro i hi
  have hiE := mul_nonneg (Real.rpow_nonneg hm.le (2 * β i)) (hU i hi)
  have hcorr := mul_le_mul_of_nonneg_right (local_rate hm hc hL hr) hiE
  linarith only [hcorr]

end Cusp.Differentiation


/-!
# From the unweighted derivative terms to the uniform norm bound

We use the minimum formula to supply the compression rate. The multiplier
inequality for the lower orders and the estimate of the sum involving the
unweighted derivatives U' are precisely the two analytic inputs here.
Initial size, continuity, positivity, and the norm comparison are stated
separately. All estimates hold on a regular closed interval.
-/
namespace Cusp.Bootstrap
open Set

noncomputable section

def exponent (d : ℕ) (N p : ℝ) := Weights.b (Weights.s₀ d) N p

def term (d : ℕ) (N p : ℝ) (μ U : ℝ → ℝ) (t : ℝ) :=
  μ t ^ (2 * exponent d N p) * U t

/-- The constant on the right is independent of the final spacing μ b.
The spacing function enters the assumptions as a minimum on the label space.
Neither its right derivative nor the derivative of the weighted sum is assumed. -/
theorem uniform
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {ι : Type*} (S : Finset ι) (p : ι → ℝ) (U : ι → ℝ → ℝ)
    (low F μ : ℝ → ℝ) (J D : ℝ → Z → ℝ)
    {d : ℕ} {N Cloc a b c c₀ cM D₀ M radius L ζ ν δ ε A B K C : ℝ}
    (param : Closure.Admissible c₀ cM D₀ M radius L ζ ν δ)
    (hc₀ : 0 < c₀) (hab : a ≤ b) (hc : 0 < c) (hLoc : 0 ≤ Cloc)
    (slab : Spacing.Slab J D μ a b)
    (hinit : μ a ≤ 1) (hpos : ∀ t ∈ Icc a b, ∀ z, 0 < J t z)
    (hfall : ∀ t ∈ Ico a b, ∀ z, D t z ≤ -c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hp : ∀ i ∈ S, p i ≤ N)
    (hN : 6/5 * Weights.s₀ d + Cloc/(2*c) + 1 < 3/20 * N)
    (hU : ∀ t ∈ Icc a b, ∀ i ∈ S, 0 ≤ U i t)
    (hl : ∀ t ∈ Icc a b, 0 ≤ low t)
    (hcont : ContinuousOn
      (fun t => (∑ i ∈ S, term d N (p i) μ (U i) t) + low t) (Icc a b))
    (hstart : (∑ i ∈ S, term d N (p i) μ (U i) a) + low a ≤ C * ε^2)
    (hcmp : ∀ t ∈ Icc a b,
      F t ^ 2 ≤ K * ((∑ i ∈ S, term d N (p i) μ (U i) t) + low t + ε^2))
    (high : ∀ t ∈ Ico a b, ∀ q, HasDerivWithinAt μ q (Ici t) t →
      ∃ U' : ι → ℝ, (∀ i ∈ S, HasDerivWithinAt (U i) (U' i) (Ici t) t) ∧
      (∑ i ∈ S, μ t ^ (2 * exponent d N (p i)) * U' i) ≤
        (∑ i ∈ S, (2 * (1 + 1/20) * p i * (-q / μ t) + Cloc / μ t) *
          term d N (p i) μ (U i) t) + A * (μ t ^ (-(4:ℝ)/5) * F t ^ 2 + ε^2))
    (lower : ∀ t ∈ Ico a b, ∃ L' X Y : ℝ,
      HasDerivWithinAt low L' (Ici t) t ∧
      L' ≤ (-c₀ + 2*ζ + D₀*ν*δ) * Y^2 + (-ν*cM + L + D₀*ν*δ) * X^2
          + B * (μ t ^ (-(9:ℝ)/10) * F t ^ 2 + ε^2)) :
    F b ^ 2 ≤ K * (Real.exp (10 * ((A+B)*(K+1)) / c) * (C+1) * ε^2) := by
  have hw := Spacing.clock slab hab hc hinit hpos hfall
  refine Hierarchy.uniform_from_two_estimates S p
    (fun t i => term d N (p i) μ (U i) t) low F μ
    param hc₀ hw hA hB hK hp hN ?_ hl hcont hstart hcmp ?_
  · intro t ht i hi
    exact mul_nonneg (Real.rpow_nonneg (hw.pos t ht).le _) (hU t ht i hi)
  · intro t ht
    have hti := Ico_subset_Icc_self ht
    obtain ⟨q,dq,hq⟩ := hw.falls t ht
    obtain ⟨U',hU',hh⟩ := high t ht q dq
    have hr : c ≤ -q := by linarith only [hq]
    obtain ⟨H',dH,top⟩ := Differentiation.top_estimate S
      (fun i => exponent d N (p i)) p U U' (hw.pos t hti) dq hU'
      (hU t hti) hc hLoc hr hh
    obtain ⟨L',X,Y,dL,bot⟩ := lower t ht
    exact ⟨H',L',-q / μ t,X,Y,dH,dL,div_nonneg (hc.le.trans hr) (hw.pos t hti).le,top,bot⟩

end
end Cusp.Bootstrap
