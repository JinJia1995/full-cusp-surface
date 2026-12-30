import MHDFourCusp.Wall
import MHDFourCusp.PlaneBlock
import MHDFourCusp.Crossing

/-!
# Wall changes for the four magnetosonic families

The wall estimate applies directly to smooth plane solutions with constant
entropy and longitudinal induction. This file also supplies the geometric
count of changes and the cost of transport on one exterior segment.
-/
set_option autoImplicit false

namespace MHDFourCusp.Wall
open Set Topology Filter
open scoped ContDiff
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Distinct wall times on a ray are indexed by the family and the side.
The hypothesis on each foreign family is the chart and speed gap used
in the crossing lemma. No comparison of crossing times is needed. -/
theorem wall_count {j : ι} {n : ℕ} {I : Set ℝ} {Y c : ℝ → ℝ}
    {X α : ι → Point → ℝ} {ci : ι → ℝ → ℝ} {σ : ι → ℝ} {δ A : ℝ}
    (hI : Convex ℝ I)
    (hseg : ∀ i, i ≠ j → Crossing.Segment (X i) (α i) Y (ci i) c I (σ i) δ)
    (t : Fin n → ℝ) (ht : Function.Injective t) (hm : ∀ k, t k ∈ I)
    (hwall : ∀ k, ∃ i, i ≠ j ∧ |Crossing.label (α i) Y (t k)| = A) :
    n ≤ 2 * Fintype.card ι := by
  classical
  choose family foreign wall using hwall
  let side (k : Fin n) := decide (Crossing.label (α (family k)) Y (t k) = A)
  have hside (k : Fin n) :
      Crossing.label (α (family k)) Y (t k) = if side k then A else -A := by
    have ha : 0 ≤ A := (abs_nonneg _).trans_eq (wall k)
    rcases (abs_eq ha).mp (wall k) with h | h
    · simp [side, h]
    · by_cases he : Crossing.label (α (family k)) Y (t k) = A
      · simp [side, he]
      · simp only [side, decide_eq_true_eq, if_neg he]
        exact h
  let pair := fun k => (side k, family k)
  have hinj : Function.Injective pair := by
    intro k l he
    have hside' : side k = side l := congrArg Prod.fst he
    have hf : family k = family l := congrArg Prod.snd he
    apply ht
    apply ((hseg _ (foreign k)).strictMono hI).injOn (hm k) (hm l)
    dsimp only
    rw [hside k, hside', hf, hside l]
  simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] using
    Fintype.card_le_of_injective pair hinj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exterior increment has one additional power of ε if the time
length is bounded by L/ε and the wave size is O(ε^p) with p ≥ 2. -/
theorem exterior_cost (S : System E ι) (j : ι) (m : ℕ)
    {K : Set E} (hK : IsCompact K) (hΩ : K ⊆ S.Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Field E) (Y : ℝ → ℝ) (a b B ε L : ℝ) (power : ℕ),
      a ≤ b → b-a ≤ L/ε → 0 ≤ B → 0 < ε → ε ≤ 1 → 0 ≤ L → 2 ≤ power →
      B * ε^power ≤ 1 →
      (∀ t ∈ Icc a b, Regular S U (t,Y t) ∧ U (t,Y t) ∈ K ∧
        HasDerivAt Y (S.c j (U (t,Y t))) t ∧
        ∀ l k, k ≤ m → |spatial S l k U (t,Y t)| ≤ B * ε^power) →
      |spatial S j m U (b,Y b) - spatial S j m U (a,Y a)| ≤
        C * B^2 * L * ε^(power+1) := by
  obtain ⟨C,hc,hC⟩ := exterior_bound S j m hK hΩ
  refine ⟨C,hc,?_⟩
  intro U Y a b B ε L power hab hl hb he he' hL hp hsmall hsol
  let F := fun t => spatial S j m U (t,Y t)
  let G := fun t => D S j (spatial S j m) U (t,Y t)
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt F (G t) (Icc a b) t := by
    have hs := hsol t ht
    have hf := Smooth.atPoint (smooth_spatial S j m) hs.1
    exact (hf.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk hs.2.2.1)).hasDerivWithinAt
  have hg (t : ℝ) (ht : t ∈ Icc a b) : ‖G t‖ ≤ C * (B * ε^power)^2 := by
    rw [Real.norm_eq_abs]
    obtain ⟨h,hk,_,hw⟩ := hsol t ht
    exact hC _ _ h hk _ (by positivity) hsmall hw
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hg (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have hpow := pow_le_pow_of_le_one he.le he' (by omega : power + 1 + 1 ≤ power * 2)
  refine h.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_)
  rw [mul_pow, ← pow_mul]
  calc
    _ ≤ C * (B^2 * ε^(power+1+1)) * (L/ε) := by gcongr
    _ = _ := by rw [pow_succ ε (power+1)]; field_simp; ring

open MHD

/-- The actual MHD system, with all four rows and columns. -/
def mhd : System State Family where
  Ω := oblique
  C := longitudinal
  c := eigenvalue
  r := column
  ℓ := magnetosonicRow
  speed := fun i _ hu => eigenvalue_smooth i hu
  col := fun i _ hu => column_smooth i hu
  row := fun i _ hu => magnetosonicRow_smooth i hu
  right := fun i _ hu => column_eigen i hu
  left := fun i _ hu => magnetosonicRow_eigen i hu

/-- For the invariant plane block the gradient decomposition in `Regular`
follows from the constant components of the state. -/
theorem mhd_regular {U : Field State} {q : Point} {b : ℝ}
    (hplane : ∀ᶠ z in 𝓝 q, PlaneBlock.Plane b (U z))
    (hu : U q ∈ oblique) (hs : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ U z)
    (hpde : ∀ᶠ z in 𝓝 q, fderiv ℝ U z (1,0) + longitudinal (U z) (fderiv ℝ U z (0,1)) = 0) :
    Regular mhd U q := by
  have hmem := hs.self_of_nhds.continuousAt (oblique_open.mem_nhds hu)
  filter_upwards [hplane.eventually_nhds, hs, hpde, hmem] with z hz hsm he hΩ
  refine ⟨hΩ,hsm,eq_neg_of_add_eq_zero_left he,?_⟩
  exact PlaneBlock.derivative_decompose (hsm.differentiableAt (by simp)) hz hΩ (0,1)

theorem rest_bound (i : Family) : |i.c| < 7/4 := by
  have hd : Family.d < 5/2 := by nlinarith [Family.d_sq]
  rw [Family.abs_c, Family.speed]
  rcases i.branch_cases with h | h <;> linarith

theorem rest_gap {i j : Family} (h : i.index < j.index) : 1 ≤ j.c - i.c := by
  cases i <;> cases j <;> norm_num [Family.index, Family.c, Family.sign,
    Family.speed, Family.branch] at h ⊢ <;> linarith [Family.d_lower]

/-- The speed gap compares states at distinct points, as required to
separate the incoming strips. The constants 2 and 1/2 are uniform. -/
theorem mhd_gap_ball :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall rest R ⊆ oblique ∧
      (∀ i, ∀ u ∈ Metric.closedBall rest R, |eigenvalue i u| ≤ 2) ∧
      (∀ i j : Family, i.index < j.index → ∀ u ∈ Metric.closedBall rest R,
        ∀ z ∈ Metric.closedBall rest R, 1/2 ≤ eigenvalue j z - eigenvalue i u) := by
  have hnear : ∀ᶠ u in 𝓝 rest, u ∈ oblique ∧ ∀ i, |eigenvalue i u - i.c| < 1/4 := by
    refine Filter.Eventually.and (oblique_open.mem_nhds rest_oblique)
      (Filter.eventually_all.mpr fun i => ?_)
    have hc := ((eigenvalue_smooth i rest_oblique).continuousAt.sub
      (continuousAt_const (y := i.c))).abs
    exact hc (gt_mem_nhds (show |eigenvalue i rest - i.c| < 1/4 by simp))
  obtain ⟨R,hR,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  refine ⟨R,hR,fun _ hu => (hball hu).1,?_,?_⟩
  · intro i u hu
    have hx := abs_sub_le (eigenvalue i u) i.c 0
    rw [sub_zero, sub_zero] at hx
    linarith only [hx,(hball hu).2 i,rest_bound i]
  · intro i j hij u hu z hz
    have hi := (abs_lt.mp ((hball hu).2 i)).2
    have hj := (abs_lt.mp ((hball hz).2 j)).1
    linarith only [hi,hj,rest_gap hij]

theorem mhd_wall_count {j : Family} {n : ℕ} {I : Set ℝ} {Y c : ℝ → ℝ}
    {X α : Family → Point → ℝ} {ci : Family → ℝ → ℝ} {σ : Family → ℝ} {δ A : ℝ}
    (hI : Convex ℝ I)
    (hseg : ∀ i, i ≠ j → Crossing.Segment (X i) (α i) Y (ci i) c I (σ i) δ)
    (t : Fin n → ℝ) (ht : Function.Injective t) (hm : ∀ k, t k ∈ I)
    (hwall : ∀ k, ∃ i, i ≠ j ∧ |Crossing.label (α i) Y (t k)| = A) :
    n ≤ 8 := by
  have h := wall_count hI hseg t ht hm hwall
  exact h.trans (by decide)

/-- On the chosen state ball any sequence of at most eight changes has
leading coefficient at most (4^N)^8 times the initial coefficient. -/
theorem mhd_wall_bound :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall rest R ⊆ oblique ∧
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n power : ℕ) (a b A₀ B ε L : ℝ),
      m ≤ N → n ≤ 8 → 1 ≤ power → 0 ≤ A₀ → 0 ≤ B → 0 ≤ ε → ε ≤ 1 →
      B * ε^power ≤ 1 → 0 ≤ L → |a| ≤ A₀ * ε^power →
      Route (Change mhd (Metric.closedBall rest R) m (B * ε^power))
        (L * ε^(power+1)) n a b →
      |b| ≤ (4^N)^8 * A₀ * ε^power +
        (4^N)^8 * (9 * L + 8 * (C * B^2)) * ε^(power+1) := by
  obtain ⟨R,hR,hsub,hM,hg⟩ := mhd_gap_ball
  refine ⟨R,hR,hsub,fun N => ?_⟩
  have hgap : ∀ i j, i ≠ j → ∀ u ∈ Metric.closedBall rest R,
      1/2 ≤ |mhd.c i u - mhd.c j u| := by
    intro i j h u hu
    rcases lt_or_gt_of_ne (Family.index_injective.ne h) with hl|hl
    · rw [abs_sub_comm]
      exact (hg i j hl u hu u hu).trans (le_abs_self _)
    · exact (hg j i hl u hu u hu).trans (le_abs_self _)
  have h := finite_wall_bound mhd N 8 (isCompact_closedBall rest R) hsub hM
    (by norm_num : (0:ℝ) < 1/2) hgap
  norm_num [multiplier, max_def] at h
  exact h

end
end MHDFourCusp.Wall
