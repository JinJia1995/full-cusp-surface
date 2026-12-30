import MHDFourCusp.Crossing
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Sum

/-!
# Differentiation at fixed characteristic label and crossing estimates

Section 3, `ip:recover` through `ip:cross-cost`. The time derivative in the
chart is taken at fixed initial label. In particular it differs from the time
derivative along a crossing ray.

We first commute the equation at order m. The commutator at this order
contains label derivatives only below m. Thus the same equation recovers
each of these derivatives by division by the speed gap. No lower bound on
the spacing enters the resulting constants.
-/

set_option autoImplicit false

namespace MHDFourCusp.Commuted

open Filter Set Topology Finset Crossing
open scoped ContDiff
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Field := Point → ℝ
abbrev Smooth (f : Field) (q : Point) := ContDiffAt ℝ ∞ f q

def D (v : Point) (f : Field) (q : Point) := fderiv ℝ f q v
def T (m : ℕ) (f : Field) := (D (1, 0))^[m] f
def L (f : Field) := D (0, 1) f

variable {q : Point} {f g : Field}

@[simp] theorem T_zero (f : Field) : T 0 f = f := rfl

theorem T_succ (m : ℕ) (f : Field) : T (m+1) f = D (1,0) (T m f) :=
  Function.iterate_succ_apply' _ _ _

theorem T_succ' (m : ℕ) (f : Field) : T (m+1) f = T m (D (1,0) f) :=
  Function.iterate_succ_apply _ _ _

theorem D_smooth (v : Point) (hf : Smooth f q) : Smooth (D v f) q :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem T_smooth (m : ℕ) (hf : Smooth f q) : Smooth (T m f) q := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [T_succ]; exact D_smooth _ ih

theorem T_congr (m : ℕ) (he : f =ᶠ[𝓝 q] g) : T m f q = T m g q := by
  suffices h : T m f =ᶠ[𝓝 q] T m g from h.eq_of_nhds
  induction m with
  | zero => exact he
  | succ m ih =>
    rw [T_succ, T_succ]
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with z hz
    exact DFunLike.congr_fun hz _

private theorem diff_near (hf : Smooth f q) : ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ f z :=
  ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
    fun _ hz => hz.differentiableAt le_rfl

theorem T_add (m : ℕ) (hf : Smooth f q) (hg : Smooth g q) :
    T m (fun z => f z + g z) q = T m f q + T m g q := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [T_succ', T_succ' m f, T_succ' m g, ← ih (D_smooth _ hf) (D_smooth _ hg)]
    apply T_congr
    filter_upwards [diff_near hf, diff_near hg] with z hfz hgz
    simp only [D, fderiv_add hfz hgz, ContinuousLinearMap.add_apply]

theorem T_sum {ι : Type*} [Fintype ι] (m : ℕ) {a : ι → Field} (ha : ∀ i, Smooth (a i) q) :
    T m (fun z => ∑ i, a i z) q = ∑ i, T m (a i) q := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [T_succ']
    rw [← ih (a := fun i => D (1,0) (a i)) (fun i => D_smooth _ (ha i))]
    apply T_congr
    have h : ∀ᶠ z in 𝓝 q, ∀ i, DifferentiableAt ℝ (a i) z :=
      eventually_all.mpr fun i => diff_near (ha i)
    filter_upwards [h] with z hz
    have hh := (HasFDerivAt.sum (u := univ) (fun i _ => (hz i).hasFDerivAt)).fderiv
    simp only [D, hh, ContinuousLinearMap.sum_apply]

theorem T_L (m : ℕ) (hf : Smooth f q) : T m (L f) q = L (T m f) q := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [T_succ', T_succ' m f, ← ih (D_smooth _ hf)]
    apply T_congr
    filter_upwards [(hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually
      (by decide)] with z hz
    have h := (hz.fderiv_right (m := 1) (by decide)).differentiableAt le_rfl
    have he (v w : Point) : D v (D w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
      simpa [D] using DFunLike.congr_fun (h.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).fderiv v
    rw [L, L, he, he, hz.isSymmSndFDerivAt (by simp) (1,0) (0,1)]

/-- Pascal's rule for the two sums produced by the first product rule. -/
private theorem pascal (m : ℕ) (F G : ℕ → ℝ) :
    (∑ k ∈ range (m+1), (m.choose k : ℝ) * (F (k+1) * G (m-k))) +
    (∑ k ∈ range (m+1), (m.choose k : ℝ) * (F k * G (m-k+1))) =
    ∑ k ∈ range (m+2), ((m+1).choose k : ℝ) * (F k * G (m+1-k)) := by
  let a (k : ℕ) := (m.choose k : ℝ) * (F k * G (m+1-k))
  have hb : (∑ k ∈ range (m+1), (m.choose k : ℝ) * (F k * G (m-k+1))) =
      (∑ k ∈ range (m+1), a (k+1)) + a 0 := by
    rw [← sum_range_succ', sum_range_succ a (m+1)]
    have ha0 : a (m+1) = 0 := by simp [a]
    rw [ha0, add_zero]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < m+1 := mem_range.mp hk
    dsimp only [a]
    rw [show m-k+1 = m+1-k by omega]
  rw [hb, ← add_assoc, ← sum_add_distrib, sum_range_succ' _ (m+1)]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    simp only [a, Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add, add_mul]
  · simp [a]

/-- The exact Leibniz formula, with every derivative taken at the same label. -/
theorem leibniz (m : ℕ) (hf : Smooth f q) (hg : Smooth g q) :
    T m (fun z => f z * g z) q =
      ∑ k ∈ range (m+1), (m.choose k : ℝ) * (T k f q * T (m-k) g q) := by
  induction m generalizing f g with
  | zero => simp
  | succ m ih =>
    have h : D (1,0) (fun z => f z * g z) =ᶠ[𝓝 q]
        fun z => D (1,0) f z * g z + f z * D (1,0) g z := by
      filter_upwards [diff_near hf, diff_near hg] with z hfz hgz
      unfold D
      rw [(hfz.hasFDerivAt.mul hgz.hasFDerivAt).fderiv, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [T_succ', T_congr m h, T_add m ((D_smooth _ hf).mul hg) (hf.mul (D_smooth _ hg)),
      ih (D_smooth _ hf) hg, ih hf (D_smooth _ hg)]
    exact pascal m (fun k => T k f q) (fun k => T k g q)

variable {J gap W F : Field}

/-- At a point of the strip, the actual equation holds in a neighbourhood.
No bounds on the mixed derivatives are part of this definition. -/
structure EquationAt (J gap W F : Field) (q : Point) : Prop where
  smoothJ : Smooth J q
  smoothGap : Smooth gap q
  smoothW : Smooth W q
  equation : (fun z => J z * D (1,0) W z + gap z * L W z) =ᶠ[𝓝 q] F

/-- The index k in this remainder represents the positive order k+1.
Both time indices on W are at most m whenever k < m. -/
def remainder (m : ℕ) (J gap W : Field) (q : Point) : ℝ :=
  ∑ k ∈ range m, (m.choose (k+1) : ℝ) *
    (T (k+1) J q * T (m-(k+1)+1) W q + T (k+1) gap q * L (T (m-(k+1)) W) q)

theorem EquationAt.commuted (h : EquationAt J gap W F q) (m : ℕ) :
    source (T m W) q (J q) (gap q) = T m F q - remainder m J gap W q := by
  have ht : Smooth (D (1,0) W) q := D_smooth _ h.smoothW
  have hl : Smooth (L W) q := D_smooth _ h.smoothW
  rw [eq_sub_iff_add_eq, ← T_congr m h.equation, T_add m (h.smoothJ.mul ht) (h.smoothGap.mul hl),
    leibniz m h.smoothJ ht, leibniz m h.smoothGap hl, ← sum_add_distrib, sum_range_succ']
  simp only [T_L _ h.smoothW, ← T_succ', T_zero, Nat.choose_zero_right, Nat.cast_one,
    one_mul, Nat.sub_zero]
  rw [add_comm]
  congr 1
  · unfold remainder
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add]
  · rw [T_succ]
    rfl

/-- Label recovery only divides by the speed difference. -/
theorem EquationAt.recover (h : EquationAt J gap W F q) (m : ℕ) (hg : gap q ≠ 0) :
    L (T m W) q =
      (T m F q - remainder m J gap W q - J q * T (m+1) W q) / gap q := by
  rw [← h.commuted m, T_succ, source]
  exact (eq_div_iff hg).mpr (by
    unfold L D
    ring)

private theorem sum_choose_real (m : ℕ) :
    ∑ k ∈ range (m+1), (m.choose k : ℝ) = 2 ^ m := by
  exact_mod_cast Nat.sum_range_choose m

private theorem binomial_bound {m : ℕ} {H : ℕ → ℝ} {K : ℝ}
    (h : ∀ k < m, |H k| ≤ K) (hK : 0 ≤ K) :
    |∑ k ∈ range m, (m.choose (k+1) : ℝ) * H k| ≤ 2 ^ m * K := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ range m, (m.choose (k+1) : ℝ) * K := by
      refine sum_le_sum fun k hk => ?_
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (h k (mem_range.mp hk)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_choose_real, sum_range_succ']
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hK

/-- A bound for pure time derivatives at one point, through order N. -/
structure Jet (N : ℕ) (q : Point) (f : Field) (M : ℝ) : Prop where
  smooth : Smooth f q
  bound : ∀ m ≤ N, |T m f q| ≤ M

variable {N m p : ℕ} {K R δ ε η B C : ℝ}

theorem Jet.nonneg (h : Jet N q f B) : 0 ≤ B := (abs_nonneg _).trans (h.bound 0 (zero_le _))

theorem Jet.mono (h : Jet N q f B) (hBC : B ≤ C) : Jet N q f C :=
  ⟨h.smooth, fun m hm => (h.bound m hm).trans hBC⟩

theorem Jet.add (hf : Jet N q f B) (hg : Jet N q g C) :
    Jet N q (fun z => f z + g z) (B+C) := by
  refine ⟨hf.smooth.add hg.smooth, fun m hm => ?_⟩
  rw [T_add m hf.smooth hg.smooth]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound m hm) (hg.bound m hm))

theorem Jet.mul (hf : Jet N q f B) (hg : Jet N q g C) :
    Jet N q (fun z => f z * g z) (2^N * (B*C)) := by
  refine ⟨hf.smooth.mul hg.smooth, fun m hm => ?_⟩
  rw [leibniz m hf.smooth hg.smooth]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ range (m+1), (m.choose k : ℝ) * (B * C) := by
      refine sum_le_sum fun k hk => ?_
      rw [abs_mul, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
      exact mul_le_mul (hf.bound k (hkm.trans hm)) (hg.bound _ ((Nat.sub_le _ _).trans hm))
        (abs_nonneg _) hf.nonneg
    _ ≤ _ := by
      rw [← sum_mul, sum_choose_real]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm)
        (mul_nonneg hf.nonneg hg.nonneg)

theorem Jet.sum {ι : Type*} [Fintype ι] {a : ι → Field}
    (h : ∀ i, Jet N q (a i) B) : Jet N q (fun z => ∑ i, a i z) (Fintype.card ι * B) := by
  refine ⟨ContDiffAt.sum fun i _ => (h i).smooth, fun m hm => ?_⟩
  rw [T_sum m (fun i => (h i).smooth)]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : ι, B := sum_le_sum fun i _ => (h i).bound m hm
    _ = _ := by simp

/-- Independent coefficient arrays allow the linear and quadratic forms of
any one of the transported components. Zero entries can mask unwanted terms. -/
def forcing {ι : Type*} [Fintype ι] (v J : Field)
    (a : ι → Field) (b : ι → ι → Field) (w : ι → Field) (z : Point) : ℝ :=
  v z * (∑ i, a i z * w i z) + J z * (∑ i, ∑ j, b i j z * w i z * w j z)

/-- The power of ε and the number of summands are kept separate. -/
def forcingCost (N d : ℕ) (K : ℝ) :=
  2^N * (K * (d * (2^N * (K*K)))) + 2^N * (K * (d * (d * (2^N * ((2^N * (K*K))*K)))))

theorem forcingCost_nonneg (N d : ℕ) (hK : 0 ≤ K) : 0 ≤ forcingCost N d K := by
  unfold forcingCost
  positivity

/-- Take η = ε^p. A linear term with the strong amplitude costs εη and
the quadratic term costs η² ≤ εη. Only the pure time derivatives enter. -/
theorem forcing_bound {ι : Type*} [Fintype ι] {v : Field}
    {a : ι → Field} {b : ι → ι → Field} {w : ι → Field}
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hle : η ≤ ε)
    (hv : Jet N q v (K*ε)) (hJ : Jet N q J K)
    (ha : ∀ i, Jet N q (a i) K) (hb : ∀ i j, Jet N q (b i j) K)
    (hw : ∀ i, Jet N q (w i) (K*η)) :
    Jet N q (forcing v J a b w) (forcingCost N (Fintype.card ι) K * (ε * η)) := by
  have h₁ := hv.mul (Jet.sum (fun i => (ha i).mul (hw i)))
  have h₂ := hJ.mul (Jet.sum (fun i => Jet.sum (fun j => ((hb i j).mul (hw i)).mul (hw j))))
  apply (h₁.add h₂).mono
  let d : ℝ := Fintype.card ι
  let c := 2^N * (K * (d * (d * (2^N * ((2^N * (K*K))*K)))))
  have hc : 0 ≤ c := by unfold c d; positivity
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hη) hc
  unfold forcingCost
  dsimp only [c, d] at hh
  linarith only [hh]

/-- Common constants, independent of the chart point. -/
structure Scale (K R δ ε η : ℝ) : Prop where
  K_nonneg : 0 ≤ K
  R_nonneg : 0 ≤ R
  gap_pos : 0 < δ
  weak_nonneg : 0 ≤ η
  weak_le : η ≤ ε
  small : ε ≤ 1

theorem Scale.nonneg (h : Scale K R δ ε η) : 0 ≤ ε :=
  h.weak_nonneg.trans h.weak_le

/-- The input estimates are on pure time derivatives. In particular the
right side has its own constant R, obtained from `forcing_bound` for the
polynomial source. The spacing itself can be small. -/
structure Bounds (N : ℕ) (K R δ ε η : ℝ) (J gap W F : Field) (q : Point) : Prop where
  eqn : EquationAt J gap W F q
  J_zero : |J q| ≤ K
  J_pos_order : ∀ n, 1 ≤ n → n ≤ N → |T n J q| ≤ K*ε
  gap_lower : δ ≤ |gap q|
  gap_pos_order : ∀ n, 1 ≤ n → n ≤ N → |T n gap q| ≤ K*η
  weak : ∀ n ≤ N, |T n W q| ≤ K*η
  rhs : ∀ n ≤ N, |T n F q| ≤ R*(ε*η)

/-- The coefficient of η controlling all label derivatives L(T k W) for
k strictly below the given order. Each step uses the preceding coefficient. -/
def recoveryCost (K R δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 =>
    let H := recoveryCost K R δ n
    H + (R + 2^n * (K*K + K*H) + K*K) / δ

/-- The coefficient of εη controlling the commuted right side. -/
def transportCost (K R δ : ℝ) (m : ℕ) : ℝ :=
  R + 2^m * (K*K + K * recoveryCost K R δ m)

theorem recoveryCost_succ (K R δ : ℝ) (m : ℕ) :
    recoveryCost K R δ (m+1) =
      recoveryCost K R δ m + (transportCost K R δ m + K*K) / δ := by
  rw [recoveryCost]
  rfl

theorem Scale.recovery_nonneg (s : Scale K R δ ε η) (m : ℕ) :
    0 ≤ recoveryCost K R δ m := by
  have hK := s.K_nonneg
  have hR := s.R_nonneg
  have hd := s.gap_pos
  induction m with
  | zero => simp [recoveryCost]
  | succ m ih =>
    rw [recoveryCost_succ]
    unfold transportCost
    positivity

theorem Scale.transport_nonneg (s : Scale K R δ ε η) (m : ℕ) :
    0 ≤ transportCost K R δ m := by
  have hK := s.K_nonneg
  have hR := s.R_nonneg
  have hh := s.recovery_nonneg m
  unfold transportCost
  positivity

/-- The right side at order m needs at most m time derivatives of W and
strictly fewer than m time derivatives of L W. -/
theorem Bounds.transport_of_lower (h : Bounds N K R δ ε η J gap W F q)
    (s : Scale K R δ ε η) (hm : m ≤ N)
    (hl : ∀ l < m, |L (T l W) q| ≤ recoveryCost K R δ m * η) :
    |source (T m W) q (J q) (gap q)| ≤ transportCost K R δ m * (ε*η) := by
  have hK := s.K_nonneg
  have hr := s.recovery_nonneg m
  have he := s.nonneg
  have hw := s.weak_nonneg
  rw [h.eqn.commuted m, transportCost, add_mul]
  apply (abs_sub _ _).trans
  refine add_le_add (h.rhs m hm) ?_
  rw [mul_assoc (2 ^ m : ℝ)]
  unfold remainder
  apply binomial_bound _ (by positivity)
  intro k hk
  have h₁ : k+1 ≤ N := by omega
  have h₂ : m-(k+1)+1 ≤ N := by omega
  have h₃ : m-(k+1) < m := by omega
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, add_mul]
  apply add_le_add
  · calc
      _ ≤ (K*ε) * (K*η) := mul_le_mul (h.J_pos_order _ (by omega) h₁) (h.weak _ h₂)
        (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ (K*η) * (recoveryCost K R δ m * η) :=
        mul_le_mul (h.gap_pos_order _ (by omega) h₁) (hl _ h₃) (abs_nonneg _) (by positivity)
      _ ≤ (K*ε) * (recoveryCost K R δ m * η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.weak_le hK) (by positivity)
      _ = _ := by ring

/-- Recover all label derivatives strictly below order m. At the last step
the only new weak derivative used on the right is T m W. -/
theorem Bounds.recovery (h : Bounds N K R δ ε η J gap W F q)
    (s : Scale K R δ ε η) (hm : m ≤ N) :
    ∀ k < m, |L (T k W) q| ≤ recoveryCost K R δ m * η := by
  have hK := s.K_nonneg
  have hd := s.gap_pos
  have hw := s.weak_nonneg
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    have hm' : m ≤ N := by omega
    have hlow := ih hm'
    have hc := s.transport_nonneg m
    intro k hk
    rw [recoveryCost_succ, add_mul]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt | eq
    · exact (hlow k lt).trans (le_add_of_nonneg_right (by positivity))
    subst k
    refine le_add_of_nonneg_of_le (mul_nonneg (s.recovery_nonneg m) hw) ?_
    have hp : 0 < |gap q| := hd.trans_le h.gap_lower
    rw [h.eqn.recover m (abs_pos.mp hp), ← h.eqn.commuted m, abs_div, div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ hd h.gap_lower
    apply (abs_sub _ _).trans
    have hh := h.transport_of_lower s hm' hlow
    rw [add_mul, abs_mul]
    refine add_le_add (hh.trans ?_) ?_
    · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw s.small) hc
    · rw [mul_assoc]
      exact mul_le_mul h.J_zero (h.weak _ hm) (abs_nonneg _) hK

/-- Pointwise source estimate for every m ≤ N, including the top order. -/
theorem Bounds.transport (h : Bounds N K R δ ε η J gap W F q)
    (s : Scale K R δ ε η) (hm : m ≤ N) :
    |source (T m W) q (J q) (gap q)| ≤ transportCost K R δ m * (ε*η) :=
  h.transport_of_lower s hm (h.recovery s hm)

theorem Scale.power (hK : 0 ≤ K) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hε : 0 ≤ ε) (hs : ε ≤ 1) (hp : 1 ≤ p) :
    Scale K R δ ε (ε^p) := by
  refine ⟨hK, hR, hδ, by positivity, ?_, hs⟩
  simpa using pow_le_pow_of_le_one hε hs hp

/-- The data not supplied by the commutation argument. These are the
strong-amplitude and spacing bounds, the pure time bounds on the other
waves and on the smooth coefficient arrays, and the local transport
equation. There are no mixed derivative or differentiated source bounds. -/
structure StripAt {ι : Type*} [Fintype ι] (N : ℕ) (K ε η : ℝ)
    (v J gap : Field) (a : ι → Field) (b : ι → ι → Field) (w : ι → Field)
    (j : ι) (q : Point) : Prop where
  equation : EquationAt J gap (w j) (forcing v J a b w) q
  amplitude : Jet N q v (K*ε)
  spacing : |J q| ≤ K
  spacing_diff : ∀ n, 1 ≤ n → n ≤ N → |T n J q| ≤ K*ε
  gap_diff : ∀ n, 1 ≤ n → n ≤ N → |T n gap q| ≤ K*η
  linear : ∀ i, Jet N q (a i) K
  quadratic : ∀ i l, Jet N q (b i l) K
  waves : ∀ i, Jet N q (w i) (K*η)

variable {ι : Type*} [Fintype ι] {v : Field} {a : ι → Field} {b : ι → ι → Field}
  {w : ι → Field} {j : ι}

theorem StripAt.bounds (h : StripAt N K ε η v J gap a b w j q)
    (s : Scale K (forcingCost N (Fintype.card ι) K) δ ε η) (hg : δ ≤ |gap q|) :
    Bounds N K (forcingCost N (Fintype.card ι) K) δ ε η J gap (w j) (forcing v J a b w) q := by
  have hj : Jet N q J K := by
    refine ⟨h.equation.smoothJ, ?_⟩
    rintro (_|n) hn
    · exact h.spacing
    · exact (h.spacing_diff _ (by omega) hn).trans (mul_le_of_le_one_right s.K_nonneg s.small)
  exact ⟨h.equation, h.spacing, h.spacing_diff, hg, h.gap_diff, (h.waves j).bound,
    (forcing_bound s.K_nonneg s.weak_nonneg s.weak_le h.amplitude hj h.linear h.quadratic
      h.waves).bound⟩

theorem StripAt.recover_order (h : StripAt N K ε (ε^p) v J gap a b w j q)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hs : ε ≤ 1) (hp : 1 ≤ p)
    (hδ : 0 < δ) (hg : δ ≤ |gap q|) (hm : m < N) :
    |L (T m (w j)) q| ≤ recoveryCost K (forcingCost N (Fintype.card ι) K) δ N * ε^p := by
  have sc := Scale.power hK (forcingCost_nonneg N (Fintype.card ι) hK) hδ hε hs hp
  exact (h.bounds sc hg).recovery sc le_rfl m hm

variable {X α : Point → ℝ} {Y ci cj : ℝ → ℝ} {I : Set ℝ} {σ A t₀ t₁ : ℝ}

/-- The variation of every pure time derivative up to and including order N.
The speed gap in the recovery step is supplied by the same segment as the
integral estimate. Only the values of J and the gap along the crossing are
identified with physical quantities. -/
theorem crossing_cost
    (seg : Segment X α Y ci cj I σ δ) (ht : t₀ ≤ t₁)
    (hsub : Icc t₀ t₁ ⊆ I) (hl : |label α Y t₀| ≤ A) (hr : |label α Y t₁| ≤ A)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hs : ε ≤ 1) (hp : 1 ≤ p)
    (hJ : ∀ t ∈ Ioo t₀ t₁, J (t, label α Y t) = spacing X α (t, Y t))
    (hg : ∀ t ∈ Ioo t₀ t₁, gap (t, label α Y t) = cj t - ci t)
    (h : ∀ t ∈ Icc t₀ t₁, StripAt N K ε (ε^p) v J gap a b w j (t, label α Y t))
    (hm : m ≤ N) :
    |T m (w j) (t₁, label α Y t₁) - T m (w j) (t₀, label α Y t₀)| ≤
      transportCost K (forcingCost N (Fintype.card ι) K) δ m * ε^(p+1) * (2*A/δ) := by
  have sc := Scale.power hK (forcingCost_nonneg N (Fintype.card ι) hK) seg.gap_pos hε hs hp
  refine seg.crossing_cost ht hsub hl hr (mul_nonneg (sc.transport_nonneg m) (by positivity))
    (fun t ht' => (T_smooth _ (h t ht').equation.smoothW).differentiableAt (by simp)) ?_
  intro t ht'
  have hs' := Ioo_subset_Icc_self ht'
  have hg' : δ ≤ |gap (t, label α Y t)| := by
    have hh := (seg.gap t (hsub hs')).trans (le_abs_self _)
    rwa [abs_mul, seg.sign, one_mul, ← hg t ht'] at hh
  rw [← hJ t ht', ← hg t ht', pow_succ']
  exact ((h t hs').bounds sc hg').transport sc hm

end
end MHDFourCusp.Commuted
