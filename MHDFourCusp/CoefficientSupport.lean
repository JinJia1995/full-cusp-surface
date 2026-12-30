import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Taylor coefficients on straight strips

Section 3, equation `ip:support`. At order `m`, the constant speed `c i`
is on the left of the equation. The correction to the flux has a factor
of family `i`, and every term in the source has two distinct families.
No support condition on the expansions of the speeds or the interaction
coefficients is required.
-/

noncomputable section
namespace MHDFourCusp.CoefficientSupport

open Set Filter
open scoped Topology

variable {ι : Type*}

/-- Constant speeds at rest, a strict lower bound on pairwise separation,
a speed bound and the half-width of the initial support. -/
structure Frame (ι : Type*) where
  c : ι → ℝ
  M : ℝ
  δ : ℝ
  D : ℝ
  M_nonneg : 0 ≤ M
  δ_pos : 0 < δ
  D_nonneg : 0 ≤ D
  bounded : ∀ i, |c i| ≤ M
  gap : ∀ ⦃j k⦄, j ≠ k → δ ≤ |c j - c k|

namespace Frame

variable (F : Frame ι)

/-- Degree zero is unused. Its radius is set to `D` as at degree one. -/
def radius (m : ℕ) : ℝ := F.D * (1 + 4 * F.M / F.δ) ^ (m - 1)

@[simp] theorem radius_one : F.radius 1 = F.D := by simp [radius]

theorem radius_succ {m : ℕ} (hm : 1 ≤ m) :
    F.radius (m + 1) = F.radius m * (1 + 4 * F.M / F.δ) := by
  unfold radius
  rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]

theorem radius_mono : Monotone F.radius := by
  intro m n h
  have h₁ : 1 ≤ 1 + 4 * F.M / F.δ :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) F.M_nonneg) F.δ_pos.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (Nat.sub_le_sub_right h 1)) F.D_nonneg

theorem D_le_radius (m : ℕ) : F.D ≤ F.radius m := by
  simpa [show F.radius 0 = F.D by simp [radius]] using F.radius_mono (Nat.zero_le m)

theorem radius_nonneg (m : ℕ) : 0 ≤ F.radius m := F.D_nonneg.trans (F.D_le_radius m)

/-- Two different families cannot meet late in strips of radius `R`. -/
theorem time_le {j k : ι} (hjk : j ≠ k) {x t R : ℝ} (ht : 0 ≤ t)
    (hj : |x - F.c j * t| ≤ R) (hk : |x - F.c k * t| ≤ R) :
    t ≤ 2 * R / F.δ := by
  rw [le_div_iff₀' F.δ_pos]
  calc
    F.δ * t ≤ |F.c j - F.c k| * t := mul_le_mul_of_nonneg_right (F.gap hjk) ht
    _ = |(x - F.c k * t) - (x - F.c j * t)| := by
      rw [show (x - F.c k * t) - (x - F.c j * t) = (F.c j - F.c k) * t by ring,
        abs_mul, abs_of_nonneg ht]
    _ ≤ |x - F.c k * t| + |x - F.c j * t| := abs_sub _ _
    _ ≤ 2 * R := by rw [two_mul]; exact add_le_add hk hj

/-- At a meeting of two old strips the source lies in every enlarged strip. -/
theorem meeting (i : ι) {j k : ι} (hjk : j ≠ k) {x t : ℝ} (ht : 0 ≤ t)
    {m : ℕ} (hm : 1 ≤ m)
    (hj : |x - F.c j * t| ≤ F.radius m) (hk : |x - F.c k * t| ≤ F.radius m) :
    |x - F.c i * t| ≤ F.radius (m + 1) := by
  have hT := F.time_le hjk ht hj hk
  have hM : |F.c j - F.c i| ≤ 2 * F.M := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (F.bounded j) (F.bounded i))
  calc
    _ ≤ |x - F.c j * t| + |F.c j * t - F.c i * t| := abs_sub_le _ _ _
    _ = |x - F.c j * t| + |F.c j - F.c i| * t := by
      rw [← sub_mul, abs_mul, abs_of_nonneg ht]
    _ ≤ F.radius m + 2 * F.M * (2 * F.radius m / F.δ) :=
      add_le_add hj (mul_le_mul hM hT ht (mul_nonneg (by norm_num) F.M_nonneg))
    _ = F.radius (m + 1) := by rw [F.radius_succ hm]; ring

end Frame

/-- `w` and `speed` are Taylor coefficients of the waves and their speeds.
`B n i j k` is the order-`n` coefficient multiplying the pair `w j * w k`
in the equation for `w i`. -/
structure Coefficients (ι : Type*) where
  w : ℕ → ι → ℝ × ℝ → ℝ
  speed : ℕ → ι → ℝ × ℝ → ℝ
  B : ℕ → ι → ι → ι → ℝ × ℝ → ℝ

namespace Coefficients

variable (H : Coefficients ι)

def flux (m : ℕ) (i : ι) (p : ℝ × ℝ) : ℝ :=
  ∑ ν ∈ Finset.Ico 1 m, H.speed ν i p * H.w (m - ν) i p

def source [Fintype ι] [LinearOrder ι] (m : ℕ) (i : ι) (p : ℝ × ℝ) : ℝ :=
  ∑ j, ∑ k with j < k, ∑ a ∈ Finset.Ico 1 m, ∑ b ∈ Finset.Icc 1 (m - a),
    H.B (m - a - b) i j k p * H.w a j p * H.w b k p

/-- The polynomial through degree `n`. Only the positive orders of `w` occur. -/
def polynomial (n : ℕ) (ε : ℝ) (i : ι) (p : ℝ × ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, ε ^ m * H.w m i p

end Coefficients

variable {F : Frame ι} {H : Coefficients ι} {n m : ℕ} {T : ℝ}

/-- Straight transport up to order `n` on a fixed time interval. There
is no assumption of support at positive times. -/
structure Hierarchy [Fintype ι] [LinearOrder ι] (F : Frame ι) (H : Coefficients ι)
    (n : ℕ) (T : ℝ) : Prop where
  initial : ∀ m, 1 ≤ m → m ≤ n → ∀ i x, F.D < |x| → H.w m i (0, x) = 0
  continuous : ∀ m, 1 ≤ m → m ≤ n → ∀ i, ContinuousOn (H.w m i) {p | p.1 ∈ Ico 0 T}
  regular : ∀ m, 1 ≤ m → m ≤ n → ∀ i p, p.1 ∈ Ioo 0 T → DifferentiableAt ℝ (H.w m i) p
  transport : ∀ m, 1 ≤ m → m ≤ n → ∀ i p, p.1 ∈ Ioo 0 T →
    fderiv ℝ (H.w m i) p (1, F.c i) =
      H.source m i p - fderiv ℝ (H.flux m i) p (0, 1)

/-- A straight characteristic with zero source carries its initial value. -/
theorem straight {w : ℝ × ℝ → ℝ} {c t x : ℝ} (ht : t ∈ Ico 0 T)
    (hc : ContinuousOn w {p | p.1 ∈ Ico 0 T})
    (hd : ∀ p, p.1 ∈ Ioo 0 T → DifferentiableAt ℝ w p)
    (hz : ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 T → p.2 - c * p.1 = x - c * t →
      fderiv ℝ w p (1, c) = 0) : w (t, x) = w (0, x - c * t) := by
  rcases ht.1.eq_or_lt with e | pos
  · simp [← e]
  let γ : ℝ → ℝ × ℝ := fun s => (s, x - c * t + c * s)
  have hγ (s : ℝ) : HasDerivAt γ (1, c) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).prodMk
      (((hasDerivAt_id' s).const_mul c).const_add (x - c * t))
  have cont : ContinuousOn (w ∘ γ) (Icc 0 t) :=
    hc.comp (fun s _ => (hγ s).continuousAt.continuousWithinAt)
      (fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩)
  have hder (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (w ∘ γ) 0 s := by
    have hs' : (γ s).1 ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have h := (hd (γ s) hs').hasFDerivAt.comp_hasDerivAt s (hγ s)
    rw [hz _ hs' (by simp [γ])] at h
    exact h
  obtain ⟨s, _, he⟩ := exists_hasDerivAt_eq_slope (w ∘ γ) (fun _ => 0) pos cont hder
  have heq := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr pos.ne')
  simpa [Function.comp_def, γ] using sub_eq_zero.mp heq

/-- Outside a closed strip the same strict inequality persists locally. -/
private theorem outside_nhds {p : ℝ × ℝ} {c R : ℝ} (ht : p.1 ∈ Ioo 0 T)
    (hx : R < |p.2 - c * p.1|) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo 0 T ∧ R < |q.2 - c * q.1| := by
  have hc : Continuous (fun q : ℝ × ℝ => |q.2 - c * q.1|) :=
    (continuous_snd.sub (continuous_const.mul continuous_fst)).abs
  filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds ht.1 ht.2),
    hc.continuousAt.eventually (lt_mem_nhds hx)] with q hq h
  exact ⟨hq, h⟩

def Supported (F : Frame ι) (H : Coefficients ι) (m : ℕ) (T : ℝ) : Prop :=
  ∀ i (p : ℝ × ℝ), p.1 ∈ Ico 0 T → F.radius m < |p.2 - F.c i * p.1| →
    H.w m i p = 0

/-- The entire diagonal flux correction vanishes locally. We differentiate
the zero germ, so no estimate of the size of a speed derivative is needed. -/
theorem flux_derivative_zero (old : ∀ a, 1 ≤ a → a < m → Supported F H a T)
    {i : ι} {p : ℝ × ℝ} (ht : p.1 ∈ Ioo 0 T) (hx : F.radius m < |p.2 - F.c i * p.1|) :
    fderiv ℝ (H.flux m i) p = 0 := by
  have he : H.flux m i =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [outside_nhds ht hx] with q hq
    apply Finset.sum_eq_zero
    intro ν hν
    obtain ⟨hp, hn⟩ := Finset.mem_Ico.mp hν
    rw [old (m - ν) (by omega) (by omega) i q ⟨hq.1.1.le, hq.1.2⟩
      ((F.radius_mono (Nat.sub_le m ν)).trans_lt hq.2), mul_zero]
  rw [he.fderiv_eq, fderiv_const, Pi.zero_apply]

variable [Fintype ι] [LinearOrder ι]

/-- If any pair contributed, its two old strips would meet. -/
theorem source_zero (old : ∀ a, 1 ≤ a → a < m → Supported F H a T)
    {i : ι} {p : ℝ × ℝ} (ht : p.1 ∈ Ioo 0 T) (hx : F.radius m < |p.2 - F.c i * p.1|) :
    H.source m i p = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k hk
  have hjk := (Finset.mem_filter.mp hk).2.ne
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨ha₁, ham⟩ := Finset.mem_Ico.mp ha
  apply Finset.sum_eq_zero
  intro b hb
  obtain ⟨hb₁, hbm⟩ := Finset.mem_Icc.mp hb
  by_cases hj : F.radius a < |p.2 - F.c j * p.1|
  · rw [old a ha₁ ham j p ⟨ht.1.le, ht.2⟩ hj, mul_zero, zero_mul]
  by_cases hk' : F.radius b < |p.2 - F.c k * p.1|
  · rw [old b hb₁ (by omega) k p ⟨ht.1.le, ht.2⟩ hk', mul_zero]
  have hmeet := F.meeting i hjk ht.1.le (m := m - 1) (by omega)
    ((not_lt.mp hj).trans (F.radius_mono (by omega)))
    ((not_lt.mp hk').trans (F.radius_mono (by omega)))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hmeet
  exact (hx.not_le hmeet).elim

/-- Equation `ip:support` through every finite order for which the
coefficient hierarchy is available. -/
theorem Hierarchy.support (h : Hierarchy F H n T) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Supported F H m T := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have old (a : ℕ) (ha : 1 ≤ a) (ham : a < m) : Supported F H a T :=
      ih a ham ha (ham.le.trans hmn)
    rintro i ⟨t, x⟩ ht hx
    change F.radius m < |x - F.c i * t| at hx
    refine (straight (c := F.c i) ht (h.continuous m hm hmn i)
      (h.regular m hm hmn i) ?_).trans
      (h.initial m hm hmn i _ ((F.D_le_radius m).trans_lt hx))
    intro p hp he
    have hout : F.radius m < |p.2 - F.c i * p.1| := by rwa [he]
    rw [h.transport m hm hmn i p hp, source_zero old hp hout,
      flux_derivative_zero old hp hout]
    simp

theorem Hierarchy.zero_germ (h : Hierarchy F H n T) (hm : 1 ≤ m) (hmn : m ≤ n)
    {i : ι} {p : ℝ × ℝ} (ht : p.1 ∈ Ioo 0 T) (hx : F.radius m < |p.2 - F.c i * p.1|) :
    H.w m i =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [outside_nhds ht hx] with q hq
  exact h.support hm hmn i q ⟨hq.1.1.le, hq.1.2⟩ hq.2

theorem Hierarchy.derivatives_zero (h : Hierarchy F H n T) (hm : 1 ≤ m) (hmn : m ≤ n)
    {i : ι} {p : ℝ × ℝ} (ht : p.1 ∈ Ioo 0 T) (hx : F.radius m < |p.2 - F.c i * p.1|)
    (r : ℕ) : iteratedFDeriv ℝ r (H.w m i) p = 0 := by
  have he := h.zero_germ hm hmn ht hx
  have hw := he.filter_mono (nhdsWithin_le_nhds (s := Set.univ))
  rw [← iteratedFDerivWithin_univ, hw.iteratedFDerivWithin_eq he.self_of_nhds r,
    iteratedFDerivWithin_univ, iteratedFDeriv_zero_fun, Pi.zero_apply]

theorem Hierarchy.polynomial_zero_germ (h : Hierarchy F H n T) (ε : ℝ)
    {i : ι} {p : ℝ × ℝ} (ht : p.1 ∈ Ioo 0 T) (hx : F.radius n < |p.2 - F.c i * p.1|) :
    H.polynomial n ε i =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [outside_nhds ht hx] with q hq
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨ha₁, han⟩ := Finset.mem_Icc.mp ha
  rw [h.support ha₁ han i q ⟨hq.1.1.le, hq.1.2⟩ ((F.radius_mono han).trans_lt hq.2), mul_zero]

omit [Fintype ι] [LinearOrder ι] in
/-- At the entry time an exterior label is still outside its *straight*
strip. A position error at most one is sufficient. -/
theorem exterior_geometry {A a t x : ℝ} {j : ι}
    (hA : F.radius n + 1 < A) (ha : A ≤ |a|) (he : |x - F.c j * t - a| ≤ 1) :
    F.radius n < |x - F.c j * t| := by
  have h := abs_sub_le a (x - F.c j * t) 0
  rw [sub_zero, sub_zero, abs_sub_comm a] at h
  linarith

omit [Fintype ι] [LinearOrder ι] in
/-- Inside the moving strip of family `i`, every *other* family lies
outside its straight strip. This only uses the position error for `i`. -/
theorem other_geometry {A a t x : ℝ} {i j : ι} (hij : i ≠ j)
    (hA : F.radius n + 1 < A) (ht : 4 * A / F.δ < t)
    (ha : |a| ≤ A) (he : |x - F.c i * t - a| ≤ 1) :
    F.radius n < |x - F.c j * t| := by
  have hA₀ : 1 < A := by linarith [F.radius_nonneg n]
  have ht₀ : 0 ≤ t :=
    (div_nonneg (mul_nonneg (by norm_num) (by linarith)) F.δ_pos.le).trans ht.le
  have hi : |x - F.c i * t| ≤ 2 * A := by
    have h := abs_sub_le (x - F.c i * t) a 0
    rw [sub_zero, sub_zero] at h
    linarith
  by_contra! hj
  have h := F.time_le hij ht₀ hi (hj.trans (by linarith))
  rw [show 2 * (2 * A) = 4 * A by ring] at h
  exact ht.not_le h

/-- The field agrees locally with the Taylor remainder. This germ statement
allows any prescribed finite number of physical derivatives. -/
theorem Hierarchy.remainder_germ (h : Hierarchy F H n T) (ε : ℝ)
    (W : ℝ × ℝ → ℝ) {j : ι} {p : ℝ × ℝ} (ht : p.1 ∈ Ioo 0 T)
    (hx : F.radius n < |p.2 - F.c j * p.1|) :
    W =ᶠ[𝓝 p] (W - H.polynomial n ε j) := by
  filter_upwards [h.polynomial_zero_germ ε ht hx] with q hq
  simp [hq]

/-- Fixed-time entry from a Taylor error at order `n+1`.
The bound is in physical coordinates and uses the full multilinear norm. -/
theorem Hierarchy.entry (h : Hierarchy F H n T) {ε K : ℝ}
    {W : ℝ × ℝ → ℝ} {j : ι} {p : ℝ × ℝ} (ht : p.1 ∈ Ioo 0 T)
    (hx : F.radius n < |p.2 - F.c j * p.1|) (r : ℕ)
    (hR : ‖iteratedFDeriv ℝ r (W - H.polynomial n ε j) p‖ ≤ K * ε ^ (n + 1)) :
    ‖iteratedFDeriv ℝ r W p‖ ≤ K * ε ^ (n + 1) := by
  have he := h.remainder_germ ε W ht hx
  have hw := he.filter_mono (nhdsWithin_le_nhds (s := Set.univ))
  rw [← iteratedFDerivWithin_univ, hw.iteratedFDerivWithin_eq he.self_of_nhds r,
    iteratedFDerivWithin_univ]
  exact hR

theorem Hierarchy.exterior_entry (h : Hierarchy F H n T) {ε K A a t x : ℝ}
    {W : ℝ × ℝ → ℝ} {j : ι} (ht : t ∈ Ioo 0 T)
    (hA : F.radius n + 1 < A) (ha : A ≤ |a|) (he : |x - F.c j * t - a| ≤ 1)
    (r : ℕ) (hR : ‖iteratedFDeriv ℝ r (W - H.polynomial n ε j) (t, x)‖ ≤ K * ε ^ (n + 1)) :
    ‖iteratedFDeriv ℝ r W (t, x)‖ ≤ K * ε ^ (n + 1) :=
  h.entry ht (exterior_geometry hA ha he) r hR

theorem Hierarchy.other_entry (h : Hierarchy F H n T) {ε K A a t x : ℝ}
    {W : ℝ × ℝ → ℝ} {i j : ι} (hij : i ≠ j) (ht : t ∈ Ioo 0 T)
    (hA : F.radius n + 1 < A) (hl : 4 * A / F.δ < t)
    (ha : |a| ≤ A) (he : |x - F.c i * t - a| ≤ 1)
    (r : ℕ) (hR : ‖iteratedFDeriv ℝ r (W - H.polynomial n ε j) (t, x)‖ ≤ K * ε ^ (n + 1)) :
    ‖iteratedFDeriv ℝ r W (t, x)‖ ≤ K * ε ^ (n + 1) :=
  h.entry ht (other_geometry hij hA hl ha he) r hR

end MHDFourCusp.CoefficientSupport
end
