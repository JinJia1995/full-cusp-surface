import MHDFourCusp.Interaction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 3. Changing the derivative at a strip wall

We work with all smooth solutions of the same system at once. This keeps the
constants uniform in the solution and in the wall location. A jet expression
of order bound `n` and degree bound `d` uses spatial derivatives of the wave
components of order strictly less than `n`. Each term has at least `d` such
factors. Smooth functions of the undifferentiated state are coefficients.

The differential equations enter at two points. Differentiating a coefficient
produces a wave factor. The transport equation of the projected derivative
follows from the alternating identity in `Interaction`.
-/
set_option autoImplicit false

namespace MHDFourCusp.Wall
open Filter Topology
open scoped ContDiff
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Field (E : Type*) := Point → E
abbrev Expr (E : Type*) := Field E → Point → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

structure System (E ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Ω : Set E
  C : E → E →L[ℝ] E
  c : ι → E → ℝ
  r : ι → E → E
  ℓ : ι → E → E →L[ℝ] ℝ
  speed : ∀ i, ∀ u ∈ Ω, ContDiffAt ℝ ∞ (c i) u
  col : ∀ i, ∀ u ∈ Ω, ContDiffAt ℝ ∞ (r i) u
  row : ∀ i, ∀ u ∈ Ω, ContDiffAt ℝ ∞ (ℓ i) u
  right : ∀ i, ∀ u ∈ Ω, C u (r i u) = c i u • r i u
  left : ∀ i, ∀ u ∈ Ω, ∀ z, ℓ i u (C u z) = c i u * ℓ i u z

variable {S : System E ι} {U : Field E} {p : Point}
variable {f g : Expr E} {n m d k : ℕ}

def coeff (a : E → ℝ) : Expr E := fun U p => a (U p)

def diff (Y : E → Point) (f : Expr E) : Expr E :=
  fun U p => fderiv ℝ (f U) p (Y (U p))

def dx (f : Expr E) : Expr E := diff (fun _ => (0,1)) f

def w (S : System E ι) (i : ι) : Expr E :=
  fun U => Interaction.component (S.ℓ i) U (0,1)

/-- Spatial derivative at fixed physical time. -/
def spatial (S : System E ι) (j : ι) : ℕ → Expr E
  | 0 => w S j
  | m + 1 => dx (spatial S j m)

def direction (S : System E ι) (i : ι) (u : E) : Point := (1, S.c i u)
def D (S : System E ι) (i : ι) (f : Expr E) : Expr E := diff (direction S i) f

def transport (S : System E ι) (i j : ι) : ℕ → Expr E
  | 0 => w S j
  | m + 1 => D S i (transport S i j m)

/-- The decomposition is needed only for the gradient of this solution.
This permits the use of a four-dimensional invariant block in a larger system. -/
def Regular (S : System E ι) (U : Field E) (p : Point) : Prop :=
  ∀ᶠ q in 𝓝 p, U q ∈ S.Ω ∧ ContDiffAt ℝ ∞ U q ∧
    fderiv ℝ U q (1,0) = - S.C (U q) (fderiv ℝ U q (0,1)) ∧
    fderiv ℝ U q (0,1) = ∑ j, w S j U q • S.r j (U q)

theorem Regular.near (h : Regular S U p) : ∀ᶠ q in 𝓝 p, Regular S U q :=
  Filter.Eventually.eventually_nhds h

theorem Regular.mem (h : Regular S U p) : U p ∈ S.Ω :=
  (Filter.Eventually.self_of_nhds h).1

theorem Regular.smooth (h : Regular S U p) : ContDiffAt ℝ ∞ U p :=
  (Filter.Eventually.self_of_nhds h).2.1

theorem Regular.pde (h : Regular S U p) :
    fderiv ℝ U p (1,0) = - S.C (U p) (fderiv ℝ U p (0,1)) :=
  (Filter.Eventually.self_of_nhds h).2.2.1

theorem Regular.expand (h : Regular S U p) :
    fderiv ℝ U p (0,1) = ∑ j, w S j U p • S.r j (U p) :=
  (Filter.Eventually.self_of_nhds h).2.2.2

def Smooth (S : System E ι) (f : Expr E) : Prop :=
  ∀ {U p}, Regular S U p → ContDiffAt ℝ ∞ (f U) p

theorem Smooth.add (hf : Smooth S f) (hg : Smooth S g) : Smooth S (f + g) :=
  fun h => (hf h).add (hg h)

theorem Smooth.mul (hf : Smooth S f) (hg : Smooth S g) : Smooth S (f * g) :=
  fun h => (hf h).mul (hg h)

theorem Smooth.diff {Y : E → Point} (hf : Smooth S f)
    (hY : ∀ u ∈ S.Ω, ContDiffAt ℝ ∞ Y u) : Smooth S (diff Y f) :=
  fun h => ((hf h).fderiv_right (m := ∞) (by simp)).clm_apply
    ((hY _ h.mem).comp _ h.smooth)

theorem smooth_coeff {a : E → ℝ} (ha : ∀ u ∈ S.Ω, ContDiffAt ℝ ∞ a u) :
    Smooth S (coeff a) :=
  fun h => (ha _ h.mem).comp _ h.smooth

theorem smooth_w (S : System E ι) (i : ι) : Smooth S (w S i) :=
  fun h => ((S.row i _ h.mem).comp _ h.smooth).clm_apply
    ((h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem smooth_spatial (S : System E ι) (i : ι) (m : ℕ) : Smooth S (spatial S i m) := by
  induction m with
  | zero => exact smooth_w S i
  | succ m ih => exact ih.diff (Y := fun _ => (0,1)) fun _ _ => contDiffAt_const

omit [Fintype ι] in
theorem direction_smooth (S : System E ι) (i : ι) :
    ∀ u ∈ S.Ω, ContDiffAt ℝ ∞ (direction S i) u :=
  fun u hu => contDiffAt_const.prodMk (S.speed i u hu)

theorem smooth_transport (S : System E ι) (i j : ι) (m : ℕ) :
    Smooth S (transport S i j m) := by
  induction m with
  | zero => exact smooth_w S j
  | succ m ih => exact ih.diff (direction_smooth S i)

theorem Smooth.atPoint (hf : Smooth S f) (h : Regular S U p) :
    DifferentiableAt ℝ (f U) p :=
  (hf h).differentiableAt (by simp)

/-- Each term has ≥ d factors of the form ∂ₓ^k wⱼ, with k < n. -/
inductive Jet (S : System E ι) : ℕ → ℕ → Expr E → Prop where
  | coefficient {n : ℕ} (a : E → ℝ) (ha : ∀ u ∈ S.Ω, ContDiffAt ℝ ∞ a u) :
      Jet S n 0 (coeff a)
  | wave {n k : ℕ} (j : ι) (hk : k < n) : Jet S n 1 (spatial S j k)
  | zero (n d : ℕ) : Jet S n d 0
  | add {n d : ℕ} {f g : Expr E} : Jet S n d f → Jet S n d g → Jet S n d (f + g)
  | mul {n d d' : ℕ} {f g : Expr E} : Jet S n d f → Jet S n d' g → Jet S n (d + d') (f * g)
  | weaken {n d m k : ℕ} {f : Expr E} : Jet S n d f → n ≤ m → k ≤ d → Jet S m k f
  | congr {n d : ℕ} {f g : Expr E} : Jet S n d f →
      (∀ U p, Regular S U p → f U p = g U p) → Jet S n d g

theorem Jet.smooth (hf : Jet S n d f) : Smooth S f := by
  induction hf with
  | coefficient a ha => exact smooth_coeff ha
  | wave j _ => exact smooth_spatial S j _
  | zero => exact fun _ => contDiffAt_const
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | weaken _ _ _ ih => exact ih
  | congr _ eq ih =>
    intro U p h
    apply (ih h).congr_of_eventuallyEq
    filter_upwards [h.near] with q hq
    exact (eq U q hq).symm

theorem Jet.neg (hf : Jet S n d f) : Jet S n d (-f) := by
  have h : Jet S n 0 (coeff (fun _ => -1)) :=
    .coefficient _ fun _ _ => contDiffAt_const
  exact ((h.mul hf).weaken le_rfl (by simp)).congr fun U p _ => neg_one_mul (f U p)

theorem Jet.sub (hf : Jet S n d f) (hg : Jet S n d g) : Jet S n d (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Jet.sum {α : Type*} (t : Finset α) (F : α → Expr E)
    (h : ∀ j ∈ t, Jet S n d (F j)) : Jet S n d (∑ j ∈ t, F j) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _ _
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The coefficient bound is chosen before the solution, the evaluation point
and the small parameter. Only lower-order physical derivatives are tested. -/
theorem Jet.bound (hf : Jet S n d f) {K : Set E} (hK : IsCompact K) (hΩ : K ⊆ S.Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U p, Regular S U p → U p ∈ K →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (∀ j k, k < n → |spatial S j k U p| ≤ r) →
        |f U p| ≤ C * r^d := by
  induction hf with
  | coefficient a ha =>
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := a)
      (fun u hu => (ha _ (hΩ hu)).continuousAt.continuousWithinAt)
    refine ⟨|C|, abs_nonneg _, fun U p _ hk r _ _ _ => ?_⟩
    rw [pow_zero, mul_one]
    exact (Real.norm_eq_abs _ ▸ hC _ hk : |a (U p)| ≤ C).trans (le_abs_self _)
  | wave j hk =>
    refine ⟨1, zero_le_one, fun U p _ _ r _ _ hj => ?_⟩
    rw [one_mul, pow_one]
    exact hj j _ hk
  | zero =>
    refine ⟨0, le_rfl, fun U p _ _ r _ _ _ => ?_⟩
    simp
  | @add n d f g _ _ ih jh =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨B,hb,hB⟩ := jh
    refine ⟨A+B,add_nonneg ha hb,fun U p hp hk r hr hr' hw => ?_⟩
    rw [add_mul]
    exact (abs_add_le (f U p) (g U p)).trans
      (add_le_add (hA U p hp hk r hr hr' hw) (hB U p hp hk r hr hr' hw))
  | @mul n d d' f g _ _ ih jh =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨B,hb,hB⟩ := jh
    refine ⟨A*B,mul_nonneg ha hb,fun U p hp hk r hr hr' hw => ?_⟩
    change |f U p * g U p| ≤ _
    rw [abs_mul, pow_add, mul_mul_mul_comm A B]
    exact mul_le_mul (hA U p hp hk r hr hr' hw) (hB U p hp hk r hr hr' hw)
      (abs_nonneg _) (mul_nonneg ha (pow_nonneg hr d))
  | weaken _ hn hd ih =>
    obtain ⟨C,hc,hC⟩ := ih
    refine ⟨C,hc,fun U p hp hk r hr hr' hw => ?_⟩
    exact (hC U p hp hk r hr hr' fun j k h => hw j k (lt_of_lt_of_le h hn)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' hd) hc)
  | congr _ eq ih =>
    obtain ⟨C,hc,hC⟩ := ih
    refine ⟨C,hc,fun U p hp hk r hr hr' hw => ?_⟩
    rw [← eq U p hp]
    exact hC U p hp hk r hr hr' hw

theorem diff_add (Y : E → Point) (hf : Smooth S f) (hg : Smooth S g)
    (h : Regular S U p) :
    diff Y (f+g) U p = diff Y f U p + diff Y g U p := by
  have e := ((hf.atPoint h).hasFDerivAt.add (hg.atPoint h).hasFDerivAt).fderiv
  exact DFunLike.congr_fun e (Y (U p))

theorem diff_mul (Y : E → Point) (hf : Smooth S f) (hg : Smooth S g)
    (h : Regular S U p) :
    diff Y (f*g) U p = diff Y f U p * g U p + f U p * diff Y g U p := by
  have e := ((hf.atPoint h).hasFDerivAt.mul (hg.atPoint h).hasFDerivAt).fderiv
  have ht := DFunLike.congr_fun e (Y (U p))
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at ht
  exact ht.trans (by unfold diff; ring)

theorem diff_congr (Y : E → Point) (hg : ∀ U p, Regular S U p → f U p = g U p)
    (h : Regular S U p) : diff Y f U p = diff Y g U p := by
  have he : f U =ᶠ[𝓝 p] g U := h.near.mono fun q hq => hg U q hq
  exact DFunLike.congr_fun he.fderiv_eq _

/-- Express a directional derivative of U linearly in the characteristic waves. -/
theorem state_diff (h : Regular S U p) (y : Point) :
    fderiv ℝ U p y =
      ∑ j, w S j U p • ((y.2 - y.1 * S.c j (U p)) • S.r j (U p)) := by
  have split : y = y.1 • ((1,0) : Point) + y.2 • ((0,1) : Point) := by ext <;> simp
  conv_lhs => rw [split]
  rw [map_add, map_smul, map_smul, h.pde, h.expand, map_sum, ← Finset.sum_neg_distrib,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, S.right j _ h.mem, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul,
    neg_add_eq_sub, ← sub_smul]
  congr 1
  ring

/-- A derivative hitting a coefficient introduces one undifferentiated wave. -/
theorem diff_coeff {Y : E → Point} (hY : ∀ u ∈ S.Ω, ContDiffAt ℝ ∞ Y u)
    (a : E → ℝ) (ha : ∀ u ∈ S.Ω, ContDiffAt ℝ ∞ a u) :
    Jet S 1 1 (diff Y (coeff a)) := by
  let b : ι → E → ℝ := fun j u => fderiv ℝ a u
    (((Y u).2 - (Y u).1 * S.c j u) • S.r j u)
  have hb (j : ι) : Jet S 1 0 (coeff (b j)) := by
    apply Jet.coefficient
    intro u hu
    exact ((ha u hu).fderiv_right (m := ∞) (by simp)).clm_apply
      (((hY u hu).snd.sub ((hY u hu).fst.mul (S.speed j u hu))).smul (S.col j u hu))
  have he : Jet S 1 1 (∑ j, w S j * coeff (b j)) :=
    Jet.sum _ _ fun j _ => (Jet.wave (S := S) (n := 1) j (by decide : 0 < 1)).mul (hb j)
  apply he.congr
  intro U p h
  change _ = fderiv ℝ (a ∘ U) p (Y (U p))
  rw [fderiv_comp p ((ha _ h.mem).differentiableAt (by simp)) (h.smooth.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, state_diff h, map_sum]
  simp only [Finset.sum_apply, Pi.mul_apply, map_smul, smul_eq_mul, b, coeff]

theorem Jet.diff {Y : E → Point} (hf : Jet S n d f)
    (hY : ∀ u ∈ S.Ω, ContDiffAt ℝ ∞ Y u)
    (hw : ∀ j k, Jet S (k+2) 1 (diff Y (spatial S j k))) :
    Jet S (n+1) d (diff Y f) := by
  induction hf with
  | coefficient a ha => exact (diff_coeff hY a ha).weaken (by omega) (by decide)
  | wave j hk => exact (hw j _).weaken (by omega) le_rfl
  | zero =>
    apply (Jet.zero _ _).congr
    intro U p _
    simp [MHDFourCusp.Wall.diff]
  | add hf hg ih jh =>
    exact (ih.add jh).congr fun _ _ hp => (diff_add Y hf.smooth hg.smooth hp).symm
  | mul hf hg ih jh =>
    exact ((ih.mul (hg.weaken (Nat.le_succ _) le_rfl)).add
      ((hf.weaken (Nat.le_succ _) le_rfl).mul jh)).congr fun _ _ hp =>
      (diff_mul Y hf.smooth hg.smooth hp).symm
  | weaken _ hn hd ih => exact ih.weaken (Nat.succ_le_succ hn) hd
  | congr _ h ih => exact ih.congr fun _ _ hp => diff_congr Y h hp

theorem Jet.dx (hf : Jet S n d f) : Jet S (n+1) d (dx f) :=
  hf.diff (Y := fun _ => (0,1)) (fun _ _ => contDiffAt_const)
    fun j k => Jet.wave j (Nat.lt_succ_self (k+1))

def gap (S : System E ι) (i j : ι) (u : E) := S.c i u - S.c j u

omit [Fintype ι] in
theorem gap_smooth (S : System E ι) (i j : ι) (u : E) (hu : u ∈ S.Ω) :
    ContDiffAt ℝ ∞ (gap S i j) u :=
  (S.speed i u hu).sub (S.speed j u hu)

omit [Fintype ι] in
theorem D_eq (S : System E ι) (i : ι) (f : Expr E) (U : Field E) (p : Point) :
    D S i f U p = fderiv ℝ (f U) p (1,0) + S.c i (U p) * dx f U p := by
  have e : direction S i (U p) =
      (1,0) + S.c i (U p) • ((0,1) : Point) := by ext <;> simp [direction]
  rw [D, diff, e, map_add, map_smul]
  rfl

/-- The commutator costs the product of a differentiated speed and a
spatial derivative. The only second-derivative identity used is symmetry. -/
theorem commute (i : ι) (hf : Smooth S f) (h : Regular S U p) :
    D S i (dx f) U p =
      dx (D S i f) U p - dx (coeff (S.c i)) U p * dx f U p := by
  have hsymm := (hf h).isSymmSndFDerivAt (by simp; decide)
  have hd := ((hf h).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ex := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0,1) : Point) p)).fderiv
  have hv := ((S.speed i _ h.mem).comp _ h.smooth).differentiableAt (by simp)
  have ev := ((hasFDerivAt_const (1:ℝ) p).prodMk hv.hasFDerivAt)
  have em := (hd.hasFDerivAt.clm_apply ev).fderiv
  have hx := DFunLike.congr_fun ex (direction S i (U p))
  have hm := DFunLike.congr_fun em ((0,1) : Point)
  change fderiv ℝ (dx f U) p (direction S i (U p)) = _
  erw [hx]
  change _ = fderiv ℝ (D S i f U) p (0,1) - _
  erw [hm]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.flip_apply]
  rw [hsymm (direction S i (U p)) (0,1)]
  have e : ((0, dx (coeff (S.c i)) U p) : Point) =
      dx (coeff (S.c i)) U p • ((0,1) : Point) := by ext <;> simp
  change _ = fderiv ℝ (f U) p (0, dx (coeff (S.c i)) U p) + _ - _
  rw [e, map_smul, smul_eq_mul]
  simp only [dx, diff, direction, Function.comp_apply]
  ring

private theorem flux_source (S : System E ι) (j : ι) :
    Jet S 1 2 (fun U p => Interaction.exterior (S.ℓ j) (U p)
      (S.c j (U p) • fderiv ℝ U p (0,1) - S.C (U p) (fderiv ℝ U p (0,1)))
      (fderiv ℝ U p (0,1))) := by
  let a : ι → ι → E → ℝ := fun k l u =>
    (S.c j u - S.c k u) * Interaction.exterior (S.ℓ j) u (S.r k u) (S.r l u)
  have ha (k l : ι) : Jet S 1 0 (coeff (a k l)) := by
    apply Jet.coefficient
    intro u hu
    have hl := (S.row j u hu).fderiv_right (m := ∞) (by simp)
    exact (gap_smooth S j k u hu).mul
      (((hl.clm_apply (S.col k u hu)).clm_apply (S.col l u hu)).sub
        ((hl.clm_apply (S.col l u hu)).clm_apply (S.col k u hu)))
  have hw (k : ι) : Jet S 1 1 (w S k) := Jet.wave k (by decide : 0 < 1)
  have he : Jet S 1 2 (∑ k, ∑ l, coeff (a k l) * w S k * w S l) :=
    Jet.sum _ _ fun k _ => Jet.sum _ _ fun l _ => ((ha k l).mul (hw k)).mul (hw l)
  apply he.congr
  intro U p h
  have hc : S.c j (U p) • fderiv ℝ U p (0,1) - S.C (U p) (fderiv ℝ U p (0,1)) =
      ∑ k, ((S.c j (U p) - S.c k (U p)) * w S k U p) • S.r k (U p) := by
    rw [h.expand, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, S.right k _ h.mem, smul_smul, smul_smul, sub_mul, sub_smul,
      mul_comm (S.c k _)]
  rw [hc, map_sum, ContinuousLinearMap.sum_apply, h.expand]
  simp only [Finset.sum_apply, Pi.mul_apply, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, map_sum, Finset.mul_sum, coeff, a]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The transport derivative in the same family is quadratic. The input
is the original system with its left and right eigenvectors. -/
theorem self_source (S : System E ι) (j : ι) : Jet S 1 2 (D S j (w S j)) := by
  have hd : Jet S 1 1 (dx (coeff (S.c j))) :=
    diff_coeff (Y := fun _ => (0,1)) (fun _ _ => contDiffAt_const) _ (S.speed j)
  have hw : Jet S 1 1 (w S j) := Jet.wave j (by decide : 0 < 1)
  apply ((flux_source S j).sub (hd.mul hw)).congr
  intro U p h
  have hU := h.smooth.of_le (m := 2) (by decide)
  have hℓ := (S.row j _ h.mem).differentiableAt (by simp)
  have hpde := h.near.mono fun _ hq => hq.pde
  have hl := h.near.mono fun _ hq => S.left j _ hq.mem
  have hs := Interaction.conservation hU hℓ hpde hl
  have hm := diff_mul (fun _ => (0,1)) (smooth_coeff (S := S) (S.speed j)) hw.smooth h
  change _ + dx (coeff (S.c j) * w S j) U p = _ at hs
  change dx _ U p = dx _ U p * _ + _ * dx _ U p at hm
  simp only [Pi.sub_apply]
  rw [← hs, hm, D_eq]
  simp only [Pi.mul_apply, w, coeff]
  ring

/-- In the exterior region the top spatial derivative in the transport
equation is never differentiated once more. -/
theorem exterior_source (S : System E ι) (j : ι) (k : ℕ) :
    Jet S (k+1) 2 (D S j (spatial S j k)) := by
  induction k with
  | zero => exact self_source S j
  | succ k ih =>
    have hd : Jet S 1 1 (dx (coeff (S.c j))) :=
      diff_coeff (Y := fun _ => (0,1)) (fun _ _ => contDiffAt_const) _ (S.speed j)
    have hw : Jet S (k+2) 1 (spatial S j (k+1)) := Jet.wave j (Nat.lt_succ_self _)
    apply (ih.dx.sub ((hd.weaken (by omega : 1 ≤ k+2) le_rfl).mul hw)).congr
    intro U p h
    exact (commute j (smooth_spatial S j k) h).symm

omit [Fintype ι] in
theorem D_split (S : System E ι) (i j : ι) (f : Expr E) (U : Field E) (p : Point) :
    D S i f U p = D S j f U p + gap S i j (U p) * dx f U p := by
  rw [D_eq, D_eq, gap]
  ring

theorem Jet.D (hf : Jet S n d f) (i : ι) :
    Jet S (n+1) d (D S i f) := by
  apply hf.diff (direction_smooth S i)
  intro j k
  have he : Jet S (k+2) 1 (MHDFourCusp.Wall.D S j (spatial S j k)) :=
    (exterior_source S j k).weaken (Nat.le_succ _) (by decide)
  have hg : Jet S (k+2) 0 (coeff (gap S i j)) := .coefficient _ (gap_smooth S i j)
  apply (he.add (hg.mul (Jet.wave j (Nat.lt_succ_self (k+1))))).congr
  intro U p _
  exact (D_split S i j _ U p).symm

/-- The triangular transformation of derivatives. Its remainder involves
only orders strictly below m, and every term has at least two wave factors. -/
theorem wall_jet (S : System E ι) (i j : ι) (m : ℕ) :
    Jet S m 2 (transport S i j m - coeff (fun u => gap S i j u ^ m) * spatial S j m) := by
  induction m with
  | zero =>
    apply (Jet.zero _ _).congr
    intro U p _
    simp [transport, spatial, coeff]
  | succ m ih =>
    let a : E → ℝ := fun u => gap S i j u ^ m
    have ha (u : E) (hu : u ∈ S.Ω) : ContDiffAt ℝ ∞ a u := (gap_smooth S i j u hu).pow m
    have hc : Jet S (m+1) 0 (coeff a) := Jet.coefficient a ha
    have hd : Jet S (m+1) 1 (D S i (coeff a)) :=
      (diff_coeff (direction_smooth S i) a ha).weaken (by omega) le_rfl
    have hw : Jet S (m+1) 1 (spatial S j m) := Jet.wave j (Nat.lt_succ_self m)
    have hg := ((ih.D i).add (hd.mul hw)).add (hc.mul (exterior_source S j m))
    apply hg.congr
    intro U p h
    have hx := diff_add (direction S i) ih.smooth (hc.mul hw).smooth h
    change D S i (_ - coeff a * spatial S j m + coeff a * spatial S j m) U p =
      D S i _ U p + D S i _ U p at hx
    rw [sub_add_cancel] at hx
    have hy := diff_mul (direction S i) hc.smooth hw.smooth h
    change D S i _ U p = D S i _ U p * _ + _ * D S i _ U p at hy
    rw [hy, D_split S i j (spatial S j m)] at hx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, transport, spatial, pow_succ, coeff, a] at hx ⊢
    linarith only [hx]

theorem wall_bound (S : System E ι) (i j : ι) (m : ℕ)
    {K : Set E} (hK : IsCompact K) (hΩ : K ⊆ S.Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U p, Regular S U p → U p ∈ K →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (∀ l k, k < m → |spatial S l k U p| ≤ r) →
        |transport S i j m U p - gap S i j (U p)^m * spatial S j m U p| ≤ C * r^2 :=
  (wall_jet S i j m).bound hK hΩ

/-- Time differentiation with the characteristic label held fixed. -/
def chartTime (W : Point → ℝ) : ℕ → Point → ℝ
  | 0 => W
  | m + 1 => fun q => fderiv ℝ (chartTime W m) q (1,0)

def Chart (S : System E ι) (i : ι) (U : Field E) (X : Point → ℝ) (q : Point) : Prop :=
  ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ X z ∧ Regular S U (Interaction.graph X z) ∧
    fderiv ℝ X z (1,0) = S.c i (U (Interaction.graph X z))

theorem chart_identity {i : ι} {X : Point → ℝ} {q : Point} (h : Chart S i U X q)
    (j : ι) (m : ℕ) :
    chartTime (w S j U ∘ Interaction.graph X) m q =
      transport S i j m U (Interaction.graph X q) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    obtain ⟨hX,hreg,hflow⟩ := Filter.Eventually.self_of_nhds h
    have hd : chartTime (w S j U ∘ Interaction.graph X) m =ᶠ[𝓝 q]
        transport S i j m U ∘ Interaction.graph X :=
      (Filter.Eventually.eventually_nhds h).mono fun _ hz => ih hz
    have hh := Smooth.atPoint (smooth_transport S i j m) hreg
    simp only [chartTime]
    rw [hd.fderiv_eq, (Interaction.graph_derivatives hX hh).1, hflow,
      transport, D_eq]
    rfl

/-- Equation `ip:wall` for the actual time derivative in the strip chart.
The equation also holds at endpoints where the chart extends smoothly. -/
theorem chart_wall_bound (S : System E ι) (i j : ι) (m : ℕ)
    {K : Set E} (hK : IsCompact K) (hΩ : K ⊆ S.Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U X q, Chart S i U X q → U (Interaction.graph X q) ∈ K →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        (∀ l k, k < m → |spatial S l k U (Interaction.graph X q)| ≤ r) →
        |chartTime (w S j U ∘ Interaction.graph X) m q -
          gap S i j (U (Interaction.graph X q))^m * spatial S j m U (Interaction.graph X q)| ≤
            C * r^2 := by
  obtain ⟨C,hc,hC⟩ := wall_bound S i j m hK hΩ
  refine ⟨C,hc,fun U X q h hk r hr hr' hw => ?_⟩
  rw [chart_identity h]
  exact hC _ _ (Filter.Eventually.self_of_nhds h).2.1 hk r hr hr' hw

/-- One constant for a prescribed maximal order and every ordered pair
of families. It remains independent of the bootstrap size B. -/
theorem wall_uniform (S : System E ι) (N : ℕ)
    {K : Set E} (hK : IsCompact K) (hΩ : K ⊆ S.Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j m, m ≤ N → ∀ U X q,
      Chart S i U X q → U (Interaction.graph X q) ∈ K →
      ∀ B ε : ℝ, ∀ power : ℕ, 0 ≤ B → 0 ≤ ε → B * ε^power ≤ 1 →
      (∀ l k, k < m → |spatial S l k U (Interaction.graph X q)| ≤ B * ε^power) →
        |chartTime (w S j U ∘ Interaction.graph X) m q -
          gap S i j (U (Interaction.graph X q))^m * spatial S j m U (Interaction.graph X q)| ≤
            C * B^2 * ε^(2*power) := by
  choose C hc hC using fun i j (m : Fin (N+1)) => chart_wall_bound S i j m.val hK hΩ
  let c : ι × ι × Fin (N+1) → ℝ := fun t => C t.1 t.2.1 t.2.2
  have nn : ∀ t, 0 ≤ c t := fun _ => hc _ _ _
  refine ⟨∑ t, c t, Finset.sum_nonneg (fun _ _ => nn _), ?_⟩
  intro i j m hm U X q h hk B ε power hb he hr hw
  let l : Fin (N+1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have hh := hC i j l U X q h hk (B * ε^power) (by positivity) hr hw
  refine hh.trans ?_
  rw [mul_pow, ← pow_mul, mul_comm power, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := c) (fun t _ => nn t) (Finset.mem_univ (i,j,l)))
      (sq_nonneg _)) (by positivity)

/-- The corresponding exterior estimate. Here the top order m is permitted
on the right, but no derivative of order m + 1 is required. -/
theorem exterior_bound (S : System E ι) (j : ι) (m : ℕ)
    {K : Set E} (hK : IsCompact K) (hΩ : K ⊆ S.Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U p, Regular S U p → U p ∈ K →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (∀ l k, k ≤ m → |spatial S l k U p| ≤ r) →
        |D S j (spatial S j m) U p| ≤ C * r^2 := by
  obtain ⟨C,hc,hC⟩ := (exterior_source S j m).bound hK hΩ
  exact ⟨C,hc,fun U p h hk r hr hr' hw =>
    hC U p h hk r hr hr' fun l k hlt => hw l k (Nat.le_of_lt_succ hlt)⟩

/-- Each single wall multiplier is bounded in both directions. -/
def multiplier (M δ : ℝ) (N : ℕ) : ℝ := (max 1 (max (2*M) δ⁻¹))^N

theorem multiplier_ge (M δ : ℝ) (N : ℕ) : 1 ≤ multiplier M δ N := one_le_pow₀ (le_max_left _ _)

theorem multiplier_bounds {x y M δ : ℝ} {m N : ℕ} (hm : m ≤ N)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hδ : 0 < δ) (hs : δ ≤ |x-y|) :
    |(x-y)^m| ≤ multiplier M δ N ∧ |((x-y)^m)⁻¹| ≤ multiplier M δ N := by
  have h : |x-y| ≤ 2*M := by
    have ht := abs_sub_le x 0 y
    rw [sub_zero, zero_sub, abs_neg] at ht
    linarith
  have up := pow_le_pow_right₀ (le_max_left (1:ℝ) (max (2*M) δ⁻¹)) hm
  rw [abs_inv, abs_pow, ← inv_pow]
  exact ⟨(pow_le_pow_left₀ (abs_nonneg _) (h.trans ((le_max_left _ _).trans
    (le_max_right _ _))) _).trans up,
    (pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) ((inv_anti₀ hδ hs).trans
      ((le_max_right _ _).trans (le_max_right _ _))) _).trans up⟩

theorem exchange {x y M δ a b e : ℝ} {m N : ℕ} (hm : m ≤ N)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hδ : 0 < δ) (hs : δ ≤ |x-y|)
    (her : |b - (x-y)^m * a| ≤ e) :
    |b| ≤ multiplier M δ N * (|a| + e) ∧ |a| ≤ multiplier M δ N * (|b| + e) := by
  obtain ⟨h,h'⟩ := multiplier_bounds hm hx hy hδ hs
  have he := (abs_nonneg _).trans her
  have ha := multiplier_ge M δ N
  constructor
  · have ht := abs_sub_le b ((x-y)^m * a) 0
    rw [sub_zero, sub_zero, abs_mul] at ht
    rw [mul_add]
    linarith only [ht,her,mul_le_mul_of_nonneg_right h (abs_nonneg a),
      mul_le_mul_of_nonneg_right ha he]
  · have hn : (x-y)^m ≠ 0 := pow_ne_zero m (abs_pos.mp (hδ.trans_le hs))
    have ht := abs_sub_le ((x-y)^m * a) b 0
    rw [sub_zero, sub_zero, abs_sub_comm _ b] at ht
    calc
      |a| = |((x-y)^m)⁻¹| * |(x-y)^m * a| := by
        rw [← abs_mul, inv_mul_cancel_left₀ hn]
      _ ≤ multiplier M δ N * (|b| + e) :=
        mul_le_mul h' (by linarith only [ht,her]) (abs_nonneg _) (zero_le_one.trans ha)

/-- The data at one wall, in either order. Only the orders already
treated in the induction enter the physical bounds at a new wall. -/
def Change (S : System E ι) (K : Set E) (m : ℕ) (r : ℝ) (a b : ℝ) : Prop :=
  ∃ (i j : ι) (U : Field E) (X : Point → ℝ) (q : Point),
    i ≠ j ∧ Chart S i U X q ∧ U (Interaction.graph X q) ∈ K ∧
    (∀ l k, k < m → |spatial S l k U (Interaction.graph X q)| ≤ r) ∧
      let x := spatial S j m U (Interaction.graph X q)
      let t := chartTime (w S j U ∘ Interaction.graph X) m q
      (a = x ∧ b = t) ∨ (a = t ∧ b = x)

/-- A route consists of pieces with a given maximal variation and transitions
at the intermediate walls. A piece can be empty at the first or last wall. -/
inductive Route (R : ℝ → ℝ → Prop) (L : ℝ) : ℕ → ℝ → ℝ → Prop where
  | piece {a b : ℝ} : |b-a| ≤ L → Route R L 0 a b
  | through {n : ℕ} {a x y b : ℝ} :
      Route R L n a x → R x y → |b-y| ≤ L → Route R L (n+1) a b

theorem route_bound {R : ℝ → ℝ → Prop} {A e L a b : ℝ}
    (hA : 1 ≤ A) (hL : 0 ≤ L) (he : 0 ≤ e) (hw : ∀ x y, R x y → |y| ≤ A * (|x| + e))
    {n : ℕ} (path : Route R L n a b) :
    |b| ≤ A^n * (|a| + (n + 1 : ℝ) * L + (n : ℝ) * e) := by
  induction path with
  | @piece a b h =>
    have ht := abs_sub_le b a 0
    rw [sub_zero, sub_zero] at ht
    simp
    linarith only [ht,h]
  | @through n a x y b _ hxy hby ih =>
    have ht := abs_sub_le b y 0
    rw [sub_zero, sub_zero] at ht
    have hx := hw x y hxy
    have hn : 1 ≤ A^n := one_le_pow₀ hA
    have hn' : 1 ≤ A^(n+1) := one_le_pow₀ hA
    have hmul := mul_le_mul_of_nonneg_left ih (zero_le_one.trans hA)
    push_cast
    rw [pow_succ] at hn' ⊢
    linarith only [ht,hby,hx,hmul,mul_le_mul_of_nonneg_right hn' hL,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (zero_le_one.trans hA)) he]

/-- The cost of all wall changes on one characteristic.

`A₀` bounds the initial coefficient independently of the bootstrap size `B`.
`L` bounds the variation on a single piece after dividing by ε^(p+1).
The coefficient of ε^p is still independent of B, L and the particular route.
The number of changes is an explicit input, to be obtained from the crossing
geometry. Taking `T = 2 * Fintype.card ι` gives the count in Section 3. -/
theorem finite_wall_bound (S : System E ι) (N T : ℕ)
    {K : Set E} (hK : IsCompact K) (hΩ : K ⊆ S.Ω)
    {M δ : ℝ} (hM : ∀ i, ∀ u ∈ K, |S.c i u| ≤ M) (hδ : 0 < δ)
    (hgap : ∀ i j, i ≠ j → ∀ u ∈ K, δ ≤ |S.c i u - S.c j u|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n power : ℕ) (a b A₀ B ε L : ℝ),
      m ≤ N → n ≤ T → 1 ≤ power → 0 ≤ A₀ → 0 ≤ B → 0 ≤ ε → ε ≤ 1 →
      B * ε^power ≤ 1 → 0 ≤ L → |a| ≤ A₀ * ε^power →
      Route (Change S K m (B * ε^power)) (L * ε^(power+1)) n a b →
      |b| ≤ (multiplier M δ N)^T * A₀ * ε^power +
        (multiplier M δ N)^T * (((T:ℝ) + 1) * L + (T:ℝ) * (C * B^2)) * ε^(power+1) := by
  obtain ⟨C,hc,hC⟩ := wall_uniform S N hK hΩ
  refine ⟨C,hc,?_⟩
  intro m n power a b A₀ B ε L hm hn hp ha hb he he' hr hL h0 hpath
  have hA := multiplier_ge M δ N
  have hstep (x y : ℝ) (h : Change S K m (B * ε^power) x y) :
      |y| ≤ multiplier M δ N * (|x| + C * B^2 * ε^(power+1)) := by
    obtain ⟨i,j,U,X,q,hij,hq,hk,hw,hxy⟩ := h
    have her := (hC i j m hm U X q hq hk B ε power hb he hr hw).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one he he' (by omega : power+1 ≤ 2*power)) (by positivity))
    obtain ⟨h₁,h₂⟩ := exchange hm (hM i _ hk) (hM j _ hk) hδ (hgap i j hij _ hk) her
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h₁
    · exact h₂
  have ht := route_bound hA (by positivity) (by positivity) hstep hpath
  have hm' := pow_le_pow_right₀ hA hn
  have hn' : (n:ℝ) ≤ T := Nat.cast_le.mpr hn
  have hw := add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_right
    (add_le_add_right hn' 1) (by positivity : 0 ≤ L * ε^(power+1))))
    (mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ C * B^2 * ε^(power+1)))
  have hz := mul_le_mul hm' hw (by positivity) (zero_le_one.trans (one_le_pow₀ hA))
  exact ht.trans (hz.trans_eq (by ring))

end
end MHDFourCusp.Wall
