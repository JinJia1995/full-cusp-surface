import EntryChart
import EntryShift

/-!
# Inverses on physical fibers and agreement on overlaps

Strict endpoint inequalities select the inner inverse without assuming an
inverse in advance. The displacement uses only the reference slope and
the value error. To compare two charts we first identify the roots at
the base point, then use positivity on a smaller product neighborhood.
-/
namespace Cusp.FromGraph
open Set Chain Frame Normal Filter
open scoped Topology ContDiff
noncomputable section

section Scalar
variable {p q dp dq : ℝ → ℝ} {m M x y c ε a : ℝ}

theorem branch_secant
    (hp : ∀ z ∈ Icc m M, HasDerivAt p (dp z) z) (hx : x ∈ Icc m M)
    (hy : y ∈ Icc m M) (h : x < y) :
    ∃ z ∈ Icc m M, p y - p x = dp z * (y - x) := by
  have hsub : Icc x y ⊆ Icc m M := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope p dp h
    (HasDerivAt.continuousOn (fun z hz => hp z (hsub hz)))
    (fun z hz => hp z (hsub (Ioo_subset_Icc_self hz)))
  exact ⟨z,hsub (Ioo_subset_Icc_self hz), ((eq_div_iff (sub_pos.mpr h).ne').mp eq).symm⟩

theorem branch_strict (hp : ∀ z ∈ Icc m M, HasDerivAt p (dp z) z)
    (pos : ∀ z ∈ Icc m M, 0 < dp z) : StrictMonoOn p (Icc m M) := by
  intro x hx y hy h
  obtain ⟨z,hz,he⟩ := branch_secant hp hx hy h
  rw [← sub_pos,he]
  exact mul_pos (pos z hz) (sub_pos.mpr h)

theorem branch_lower (hp : ∀ z ∈ Icc m M, HasDerivAt p (dp z) z)
    (slope : ∀ z ∈ Icc m M, c ≤ dp z) (hx : x ∈ Icc m M) (hy : y ∈ Icc m M) :
    c * |x - y| ≤ |p x - p y| := by
  have step {u v : ℝ} (hu : u ∈ Icc m M) (hv : v ∈ Icc m M) (hlt : v < u) :
      c * |u - v| ≤ |p u - p v| := by
    obtain ⟨z,hz,he⟩ := branch_secant hp hv hu hlt
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_right ((slope z hz).trans (le_abs_self _)) (abs_nonneg _)
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm (p x)]
    exact step hy hx h
  · simp [h]
  · exact step hx hy h

/-- The root is in the open interval and is unique even among all
points of the closed interval. -/
def InnerRoot (p : ℝ → ℝ) (m M a x : ℝ) : Prop :=
  x ∈ Ioo m M ∧ p x = a ∧ ∀ y ∈ Icc m M, p y = a → y = x

theorem branch_root (h : m ≤ M) (hp : ∀ z ∈ Icc m M, HasDerivAt p (dp z) z)
    (pos : ∀ z ∈ Icc m M, 0 < dp z) (hl : p m < a) (hr : a < p M) :
    ∃ x, InnerRoot p m M a x := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc h (HasDerivAt.continuousOn hp) ⟨hl.le,hr.le⟩
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,he,?_⟩
  · intro eq
    exact hl.ne ((congrArg p eq).trans he)
  · intro eq
    exact hr.ne (he.symm.trans (congrArg p eq))
  · intro y hy hye
    exact (branch_strict hp pos).injOn hy hx (hye.trans he.symm)

/-- Endpoint errors alone suffice to select the two roots. Displacement
is controlled by the value error at the first root. -/
theorem inverse_pair_endpoints (h : m ≤ M) (hc : 0 < c)
    (hp : ∀ z ∈ Icc m M, HasDerivAt p (dp z) z)
    (hq : ∀ z ∈ Icc m M, HasDerivAt q (dq z) z)
    (pos : ∀ z ∈ Icc m M, 0 < dp z) (slope : ∀ z ∈ Icc m M, c ≤ dq z)
    (left : |p m - q m| ≤ ε) (right : |p M - q M| ≤ ε)
    (hl : q m + ε < a) (hr : a < q M - ε) :
    ∃ x y, InnerRoot p m M a x ∧ InnerRoot q m M a y ∧ |x - y| ≤ |p x - q x|/c := by
  have he := (abs_nonneg _).trans left
  obtain ⟨x,hx⟩ := branch_root h hp pos
    (a := a) (by linarith only [(abs_le.mp left).2,hl])
      (by linarith only [(abs_le.mp right).1,hr])
  obtain ⟨y,hy⟩ := branch_root h hq (fun z hz => hc.trans_le (slope z hz))
    (a := a) (by linarith only [he,hl]) (by linarith only [he,hr])
  refine ⟨x,y,hx,hy,?_⟩
  have hxc := Ioo_subset_Icc_self hx.1
  rw [le_div_iff₀ hc,mul_comm]
  refine (branch_lower hq slope hxc (Ioo_subset_Icc_self hy.1)).trans_eq ?_
  rw [hy.2.1,← hx.2.1,abs_sub_comm]

/-- A half-slope error preserves monotonicity. The strict margins at
the ends are measured in label units. -/
theorem inverse_pair (h : m ≤ M) (hc : 0 < c)
    (hp : ∀ z ∈ Icc m M, HasDerivAt p (dp z) z)
    (hq : ∀ z ∈ Icc m M, HasDerivAt q (dq z) z)
    (slope : ∀ z ∈ Icc m M, c ≤ dq z)
    (err : ∀ z ∈ Icc m M, |p z - q z| ≤ ε)
    (derr : ∀ z ∈ Icc m M, |dp z - dq z| ≤ c/2)
    (hl : q m + ε < a) (hr : a < q M - ε) :
    (∀ z ∈ Icc m M, c/2 ≤ dp z) ∧
    ∃ x y, InnerRoot p m M a x ∧ InnerRoot q m M a y ∧ |x - y| ≤ ε/c := by
  have hs (z : ℝ) (hz : z ∈ Icc m M) : c/2 ≤ dp z := by
    linarith only [(abs_le.mp (derr z hz)).1, slope z hz]
  obtain ⟨x,y,hx,hy,hxy⟩ := inverse_pair_endpoints h hc hp hq
    (fun z hz => (half_pos hc).trans_le (hs z hz)) slope
    (err m (left_mem_Icc.mpr h)) (err M (right_mem_Icc.mpr h)) hl hr
  exact ⟨hs,x,y,hx,hy,hxy.trans
    (div_le_div_of_nonneg_right (err x (Ioo_subset_Icc_self hx.1)) hc.le)⟩

theorem stays_neg {g : ℝ → ℝ} (hg : ContinuousOn g (Icc m M))
    (h0 : g m < 0) (hne : ∀ z ∈ Icc m M, g z ≠ 0) (hx : x ∈ Icc m M) : g x < 0 := by
  by_contra! h
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hx.1
    (hg.mono (Icc_subset_Icc_right hx.2)) ⟨h0.le,h⟩
  exact hne z (Icc_subset_Icc_right hx.2 hz) he

/-- A continuous branch with fixed label cannot first exit through
either endpoint. The label function need not be monotone outside. -/
theorem branch_trap {P : ℝ → ℝ → ℝ} {L R X : ℝ → ℝ}
    (hl : ContinuousOn L (Icc m M)) (hr : ContinuousOn R (Icc m M))
    (hx : ContinuousOn X (Icc m M)) (init : X m ∈ Ioo (L m) (R m))
    (label : ∀ t ∈ Icc m M, P t (X t) = a)
    (ends : ∀ t ∈ Icc m M, P t (L t) < a ∧ a < P t (R t)) :
    ∀ t ∈ Icc m M, X t ∈ Ioo (L t) (R t) := by
  intro t ht
  constructor
  · apply sub_neg.mp
    exact stays_neg (g := fun s => L s - X s) (hl.sub hx) (sub_neg.mpr init.1) (fun s hs h =>
      (ends s hs).1.ne ((congrArg (P s) (sub_eq_zero.mp h)).trans (label s hs))) ht
  · apply sub_neg.mp
    exact stays_neg (g := fun s => X s - R s) (hx.sub hr) (sub_neg.mpr init.2) (fun s hs h =>
      (ends s hs).2.ne ((label s hs).symm.trans (congrArg (P s) (sub_eq_zero.mp h)))) ht

end Scalar

section Geometry
variable {ι κ D E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {a t : κ} {y : ι → κ} {b : Symbols ι E} {x : D}
  {q r q' r' : D → Q ι E} {Φ Φ' : D → ℝ} {l : D →L[ℝ] ℝ}
  {U V : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {m M : ℝ}

omit [NormedSpace ℝ D] in
/-- The only closed-segment condition is at the base point. Nearby
fibers use the positive derivative on a small product neighborhood. -/
theorem branch_local {p dp : D → ℝ → ℝ}
    (hp : ∀ z r, HasDerivAt (p z) (dp z r) r) (hc : Continuous (Function.uncurry dp))
    (hl : ContinuousAt Φ x) (hr : ContinuousAt Φ' x)
    (left : Φ x ∈ Icc m M) (right : Φ' x ∈ Icc m M)
    (slope : ∀ r ∈ Icc m M, 0 < dp x r)
    (roots : ∀ᶠ z in 𝓝 x, p z (Φ z) = p z (Φ' z)) : Φ =ᶠ[𝓝 x] Φ' := by
  have center := (branch_strict (fun z _ => hp x z) slope).injOn left right roots.self_of_nhds
  have hpos : {z : D × ℝ | 0 < dp z.1 z.2} ∈ 𝓝 (x, Φ x) :=
    hc.continuousAt (Ioi_mem_nhds (slope _ left))
  obtain ⟨W,hW,S,hS,sub⟩ := mem_nhds_prod_iff.mp hpos
  obtain ⟨d,f,hd,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨u,hu,hu'⟩ := exists_between hd.1
  obtain ⟨v,hv,hv'⟩ := exists_between hd.2
  have hl' : Icc u v ∈ 𝓝 (Φ x) := Icc_mem_nhds hu' hv
  have hr' : Icc u v ∈ 𝓝 (Φ' x) := by rw [← center]; exact hl'
  filter_upwards [roots,hW,hl hl',hr hr'] with z hz hw h₁ h₂
  have pos (r : ℝ) (h : r ∈ Icc u v) : 0 < dp z r :=
    sub (a := (z,r)) ⟨hw,hs ⟨hu.trans_le h.1,h.2.trans_lt hv'⟩⟩
  exact (branch_strict (fun r _ => hp z r) pos).injOn h₁ h₂ hz

def branchLabel (e : κ → D) (a : κ) (l : D →L[ℝ] ℝ) (b : Symbols ι E)
    (U₀ : E) (V : D → E) (z : D) (r : ℝ) :=
  b.ℓ (V (z + (r-l z) • e a) - U₀)

def branchSlope (e : κ → D) (a : κ) (l : D →L[ℝ] ℝ) (b : Symbols ι E)
    (V : D → E) (z : D) (r : ℝ) :=
  b.ℓ (mixed e [a] V (z + (r-l z) • e a))

theorem branch_deriv (hV : ContDiff ℝ ∞ V) (z : D) (r : ℝ) :
    HasDerivAt (branchLabel e a l b U₀ V z) (branchSlope e a l b V z r) r := by
  have hline : HasDerivAt (fun s : ℝ => z + (s-l z) • e a) (e a) r := by
    simpa only [one_smul] using
      (((hasDerivAt_id' r).sub_const (l z)).smul_const (e a)).const_add z
  have hd := ((contDiff_infty_iff_fderiv.mp hV).1 _).hasFDerivAt.comp_hasDerivAt r hline
  exact b.ℓ.hasFDerivAt.comp_hasDerivAt r (hd.sub_const U₀)

theorem branch_continuous (hV : ContDiff ℝ ∞ V) :
    Continuous (Function.uncurry (branchSlope e a l b V)) := by
  have line : Continuous (fun z : D × ℝ => z.1 + (z.2-l z.1) • e a) :=
    continuous_fst.add ((continuous_snd.sub (l.continuous.comp continuous_fst)).smul
      continuous_const)
  exact b.ℓ.continuous.comp ((Composition.smooth e [a] hV).continuous.comp line)

variable [Fintype ι]

/-- If the physical fields agree near the first position and both
positions are in a common monotonicity interval for the second label,
the positions and all recovered graph variables coincide locally. -/
theorem ChartData.overlap (h : ChartData e t a y b q r Φ l U A U₀ x)
    (h' : ChartData e t a y b q' r' Φ' l V A U₀ x)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ' : ContDiff ℝ ∞ Φ')
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (same : U =ᶠ[𝓝 (graphMap e a l Φ x)] V)
    (left : Φ x ∈ Icc m M) (right : Φ' x ∈ Icc m M)
    (slope : ∀ z ∈ Icc m M, 0 < branchSlope e a l b V x z) :
    q =ᶠ[𝓝 x] q' ∧ Φ =ᶠ[𝓝 x] Φ' := by
  have hgm := (graphMap_deriv e a l ((contDiff_infty_iff_fderiv.mp hΦ).1 x)).continuousAt
  have roots : ∀ᶠ z in 𝓝 x, branchLabel e a l b U₀ V z (Φ z) =
      branchLabel e a l b U₀ V z (Φ' z) := by
    filter_upwards [hgm.eventually same,h.physical.pull,h'.physical.pull,h.label,h'.label]
      with z he h₁ h₂ h₃ h₄
    change (q z).1 = U (graphMap e a l Φ z) at h₁
    change (q' z).1 = V (graphMap e a l Φ' z) at h₂
    change b.ℓ (V (graphMap e a l Φ z) - U₀) = b.ℓ (V (graphMap e a l Φ' z) - U₀)
    rw [← he,← h₁,← h₂,h₃,h₄]
  have heq := branch_local (branch_deriv hV) (branch_continuous hV)
    hΦ.continuous.continuousAt hΦ'.continuous.continuousAt left right slope roots
  refine ⟨?_,heq⟩
  filter_upwards [h.entry_recover hΦ hU,h'.entry_recover hΦ' hV,heq,
    hgm.eventually same.eventuallyEq_nhds] with z h₁ h₂ hz he
  have hg : graphMap e a l Φ z = graphMap e a l Φ' z := by simp only [graphMap,hz]
  have hj : physicalJet e U (graphMap e a l Φ z) = physicalJet e V (graphMap e a l Φ z) := by
    unfold physicalJet directional
    rw [he.eq_of_nhds,he.fderiv_eq (𝕜 := ℝ)]
  rw [h₁,h₂]
  simp only [Function.comp_apply]
  rw [hj,hg]

/-- A half-slope perturbation gives the entrance factor 2/3 in the
lower bound for the spacing. All slopes are evaluated at the actual
position, even for the reference solution. -/
theorem ChartData.branch_spacing {c C : ℝ}
    (h : ChartData e t a y b q r Φ l U A U₀ x)
    (hΦ : ContDiff ℝ ∞ Φ) (hU : ContDiff ℝ ∞ U) (hc : 0 < c)
    (bounds : branchSlope e a l b V x (Φ x) ∈ Icc c C)
    (err : |branchSlope e a l b U x (Φ x) - branchSlope e a l b V x (Φ x)| ≤ c/2) :
    (q x).2.1.1 ∈ Icc ((2/3) * C⁻¹) (2 * c⁻¹) := by
  have low : c/2 ≤ branchSlope e a l b U x (Φ x) := by
    linarith only [bounds.1,(abs_le.mp err).1]
  have high : branchSlope e a l b U x (Φ x) ≤ C * (3/2) := by
    linarith only [bounds.1,bounds.2,(abs_le.mp err).2]
  have hj : (q x).2.1.1 * branchSlope e a l b U x (Φ x) = 1 :=
    (h.entry_reciprocal hΦ hU).self_of_nhds
  rw [eq_inv_of_mul_eq_one_left hj]
  constructor
  · have h' := inv_anti₀ ((half_pos hc).trans_le low) high
    rw [mul_inv_rev,inv_div] at h'
    exact h'
  · have h' := inv_anti₀ (half_pos hc) low
    rw [inv_div,div_eq_mul_inv] at h'
    exact h'

/-- Agreement of the two differences used on a collar. The two root
comparisons are independent and can use different physical intervals. -/
theorem branch_agree {U' V' : D → E} {Ψ Ψ' : D → ℝ} {m' M' : ℝ}
    (h : ChartData e t a y b q r Φ l U A U₀ x)
    (h' : ChartData e t a y b q' r' Φ' l U' A U₀ x)
    (g : ChartData e t a y b r r Ψ l V A U₀ x)
    (g' : ChartData e t a y b r' r' Ψ' l V' A U₀ x)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ' : ContDiff ℝ ∞ Φ')
    (hΨ : ContDiff ℝ ∞ Ψ) (hΨ' : ContDiff ℝ ∞ Ψ')
    (hU : ContDiff ℝ ∞ U) (hU' : ContDiff ℝ ∞ U')
    (hV : ContDiff ℝ ∞ V) (hV' : ContDiff ℝ ∞ V')
    (same : U =ᶠ[𝓝 (graphMap e a l Φ x)] U')
    (ref : V =ᶠ[𝓝 (graphMap e a l Ψ x)] V')
    (left : Φ x ∈ Icc m M) (right : Φ' x ∈ Icc m M)
    (slope : ∀ z ∈ Icc m M, 0 < branchSlope e a l b U' x z)
    (left' : Ψ x ∈ Icc m' M') (right' : Ψ' x ∈ Icc m' M')
    (slope' : ∀ z ∈ Icc m' M', 0 < branchSlope e a l b V' x z) :
    (q-r) =ᶠ[𝓝 x] (q'-r') ∧ (Φ-Ψ) =ᶠ[𝓝 x] (Φ'-Ψ') := by
  obtain ⟨h₁,h₂⟩ := h.overlap h' hΦ hΦ' hU hU' same left right slope
  obtain ⟨h₃,h₄⟩ := g.overlap g' hΨ hΨ' hV hV' ref left' right' slope'
  exact ⟨h₁.sub h₃,h₂.sub h₄⟩

end Geometry

end
end Cusp.FromGraph
