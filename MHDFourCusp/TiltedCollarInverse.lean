import MHDFourCusp.PressureChart
import FaadiBruno
import Localize
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Two derivative scales for a pressure inverse

All the input is local to a sample.  The inverse changes only one
coordinate.  Subtracting the linearization of the scalar pressure at
the image point kills the one-block term in the chain rule, leaving
only derivatives of the inverse of strictly smaller orders.

The two scales are independent: `δ` pays for one division by the
normal derivative, and `r` pays for each further derivative.  The
entrance uses `δ = ε^4, r = ε^8`, whereas the later collar uses
`δ = 1, r = ε^17`.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse
open Cusp Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {x v : E} {P : E → ℝ} {Γ : E → E} {L : E →L[ℝ] ℝ}
  {r δ ε A B K : ℝ}

private theorem finite_order (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞)))

private theorem linear_zero (M : E →L[ℝ] F) (x : E) (hn : 2 ≤ n) :
    iteratedFDeriv ℝ n M x = 0 := by
  obtain _ | _ | j := n
  · omega
  · omega
  have eq : fderiv ℝ M = fun _ : E => M := funext fun _ => M.fderiv
  apply norm_eq_zero.mp
  rw [← norm_iteratedFDeriv_fderiv,eq,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]

private theorem ignore_linear {f : E → F} (M : E →L[ℝ] F)
    (hf : ContDiffAt ℝ ∞ f x) (hn : 2 ≤ n) :
    iteratedFDeriv ℝ n (fun y => M y + f y) x = iteratedFDeriv ℝ n f x := by
  rw [iteratedFDeriv_add_apply' M.contDiff.contDiffAt (hf.of_le (finite_order n)),
    linear_zero M x hn,zero_add]

private theorem split_order (c : OrderedFinpartition n) :
    (∑ i, (c.partSize i - 1)) + c.length = n := by
  calc
    _ = ∑ i, (c.partSize i - 1 + 1) := by rw [Finset.sum_add_distrib]; simp
    _ = ∑ i, c.partSize i := Finset.sum_congr rfl fun i _ =>
      Nat.sub_add_cancel (c.partSize_pos i)
    _ = n := Chain.sizes_sum c

private theorem split_scale (c : OrderedFinpartition n) (hc : 2 ≤ c.length) (r : ℝ) :
    r^(n-1) = r^(c.length-1) * ∏ i, r^(c.partSize i-1) := by
  rw [Finset.prod_pow_eq_pow_sum,← pow_add]
  have := split_order c
  congr 1
  omega

private theorem proper_block (c : OrderedFinpartition n) (hc : 2 ≤ c.length)
    (i : Fin c.length) : c.partSize i < n := by
  have hs := split_order c
  have hi := Finset.single_le_sum (f := fun j => c.partSize j - 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  dsimp only at hi
  omega

/-- In a nonlinear remainder, every nonzero partition uses only earlier
orders of the inverse.  Its outer derivative pays for all the factors δ. -/
private theorem nonlinear {R : E → ℝ} (hn : 0 < n) (hr : 0 < r) (hd : 0 < δ)
    (hA : 0 ≤ A) (hK : 1 ≤ K) (hR : ContDiffAt ℝ ∞ R (Γ x))
    (hΓ : ContDiffAt ℝ ∞ Γ x) (zero : fderiv ℝ R (Γ x) = 0)
    (outer : ∀ l : ℕ, 2 ≤ l → l ≤ n →
      r^(l-1)*‖iteratedFDeriv ℝ l R (Γ x)‖ ≤ A*δ^l)
    (inner : ∀ l : ℕ, 1 ≤ l → l < n →
      δ*(r^(l-1)*‖iteratedFDeriv ℝ l Γ x‖) ≤ K) :
    r^(n-1)*‖iteratedFDeriv ℝ n (R ∘ Γ) x‖ ≤
      (Fintype.card (OrderedFinpartition n) : ℝ)*(A*K^n) := by
  have hK₀ := zero_le_one.trans hK
  rw [iteratedFDeriv_comp hR hΓ (finite_order n)]
  unfold FormalMultilinearSeries.taylorComp
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ r^(n-1))).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ _ : OrderedFinpartition n, A*K^n)
    (Finset.sum_le_sum fun c _ => ?_) (by simp)
  refine (mul_le_mul_of_nonneg_left (c.norm_compAlongOrderedFinpartition_le
    (iteratedFDeriv ℝ c.length R (Γ x)) (fun i => iteratedFDeriv ℝ (c.partSize i) Γ x))
    (by positivity : 0 ≤ r^(n-1))).trans ?_
  by_cases hc : 2 ≤ c.length
  · have prod : (∏ i, δ*(r^(c.partSize i-1) * ‖iteratedFDeriv ℝ (c.partSize i) Γ x‖))
        ≤ K^c.length := by
      simpa using (Finset.prod_le_prod (fun _ _ => by positivity)
        (fun i (_ : i ∈ Finset.univ) => inner _ (c.partSize_pos i) (proper_block c hc i)))
    rw [split_scale c hc r,mul_mul_mul_comm]
    refine (mul_le_mul_of_nonneg_right (outer _ hc c.length_le) (by positivity)).trans ?_
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin] at prod
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (prod.trans (pow_le_pow_right₀ hK c.length_le)) hA
  · have few : c.length = 1 := by have := c.length_pos hn; omega
    have one : ‖iteratedFDeriv ℝ c.length R (Γ x)‖ = 0 := by
      rw [few,← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero,zero,norm_zero]
    rw [one,zero_mul,mul_zero]
    positivity

private def remainder (P : E → ℝ) (z : E) : E → ℝ :=
  fun y => (-fderiv ℝ P z) y + P y

private theorem remainder_zero {z : E} (hP : ContDiffAt ℝ ∞ P z) :
    fderiv ℝ (remainder P z) z = 0 := by
  have d := ((-fderiv ℝ P z).hasFDerivAt (x := z)).add
    (hP.differentiableAt (by simp)).hasFDerivAt
  exact d.fderiv.trans (neg_add_cancel _)

private theorem split_graph (hv : ‖v‖ ≤ 1) (hx : 0 < fderiv ℝ P (Γ x) v)
    (line : ∀ᶠ y in 𝓝 x, ∃ t : ℝ, Γ y = y + t • v)
    (level : P ∘ Γ =ᶠ[𝓝 x] L) :
    ∃ (Q : ℝ →L[ℝ] E) (M : E →L[ℝ] E),
      ‖Q‖ ≤ (fderiv ℝ P (Γ x) v)⁻¹ ∧
      ‖M‖ ≤ 1+‖Q‖*(‖fderiv ℝ P (Γ x)‖+‖L‖) ∧
      Γ =ᶠ[𝓝 x] fun y => M y + Q (remainder P (Γ x) (Γ y)) := by
  let D := fderiv ℝ P (Γ x)
  let a := D v
  let Q := (ContinuousLinearMap.id ℝ ℝ).smulRight ((-a⁻¹) • v)
  let M := (ContinuousLinearMap.id ℝ E) + Q.comp (D - L)
  have ha : 0 < a := hx
  refine ⟨Q,M,?_,?_,?_⟩
  · refine Q.opNorm_le_bound (inv_pos.mpr ha).le ?_
    intro u
    change ‖u • (-a⁻¹) • v‖ ≤ a⁻¹*‖u‖
    rw [norm_smul,norm_smul,norm_neg,Real.norm_eq_abs a⁻¹,abs_of_pos (inv_pos.mpr ha)]
    rw [mul_comm a⁻¹ ‖u‖]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_pos.mpr ha).le hv)
      (norm_nonneg _)
  · exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((Q.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))))
  · filter_upwards [line,level] with y hline hy
    obtain ⟨t,ht⟩ := hline
    change P (Γ y) = L y at hy
    change Γ y = y + Q (D y - L y) + Q ((-D) (Γ y) + P (Γ y))
    rw [hy,ht,add_assoc,← map_add,ContinuousLinearMap.neg_apply,map_add D,map_smul D]
    change y + t • v = y + (D y - L y + (-(D y + t*a) + L y)) • (-a⁻¹) • v
    rw [smul_smul,show (D y - L y + (-(D y + t*a) + L y)) * -a⁻¹ = t by
      field_simp]

private theorem remainder_smooth {z : E} (hP : ContDiffAt ℝ ∞ P z) :
    ContDiffAt ℝ ∞ (remainder P z) z :=
  (-fderiv ℝ P z).contDiff.contDiffAt.add hP

/-- First derivatives at the entrance cost only one normal division. -/
theorem first_bound (hP : ContDiffAt ℝ ∞ P (Γ x)) (hΓ : ContDiffAt ℝ ∞ Γ x)
    (hv : ‖v‖ ≤ 1) (hx : 0 < fderiv ℝ P (Γ x) v)
    (line : ∀ᶠ y in 𝓝 x, ∃ t : ℝ, Γ y = y + t • v)
    (level : P ∘ Γ =ᶠ[𝓝 x] L) :
    ‖fderiv ℝ Γ x‖ ≤ 1+(fderiv ℝ P (Γ x) v)⁻¹*(‖fderiv ℝ P (Γ x)‖+‖L‖) := by
  obtain ⟨Q,M,hQ,hM,eq⟩ := split_graph hv hx line level
  have d := ((remainder_smooth hP).differentiableAt (by simp)).hasFDerivAt.comp x
    (hΓ.differentiableAt (by simp)).hasFDerivAt
  have dm := (M.hasFDerivAt (x := x)).add (Q.hasFDerivAt.comp x d)
  have h := (dm.congr_of_eventuallyEq eq).fderiv
  rw [remainder_zero hP,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,add_zero] at h
  rw [h]
  exact hM.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hQ (by positivity)))

private theorem step_bound (hn : 2 ≤ n) (hr : 0 < r) (hd : 0 < δ)
    (hA : 0 ≤ A) (hK : 1 ≤ K) (hP : ContDiffAt ℝ ∞ P (Γ x)) (hΓ : ContDiffAt ℝ ∞ Γ x)
    (hv : ‖v‖ ≤ 1) (hx : 0 < fderiv ℝ P (Γ x) v) (price : δ ≤ B*fderiv ℝ P (Γ x) v)
    (line : ∀ᶠ y in 𝓝 x, ∃ t : ℝ, Γ y = y + t • v)
    (level : P ∘ Γ =ᶠ[𝓝 x] L)
    (outer : ∀ l : ℕ, 2 ≤ l → l ≤ n →
      r^(l-1)*‖iteratedFDeriv ℝ l P (Γ x)‖ ≤ A*δ^l)
    (inner : ∀ l : ℕ, 1 ≤ l → l < n →
      δ*(r^(l-1)*‖iteratedFDeriv ℝ l Γ x‖) ≤ K) :
    δ*(r^(n-1)*‖iteratedFDeriv ℝ n Γ x‖) ≤
      B*((Fintype.card (OrderedFinpartition n) : ℝ)*(A*K^n)) := by
  obtain ⟨Q,M,hQ,_,eq⟩ := split_graph hv hx line level
  have fee : δ*‖Q‖ ≤ B := by
    apply (mul_le_mul_of_nonneg_left hQ hd.le).trans
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hx).mpr price
  have hR := remainder_smooth hP
  have hRG := hR.comp x hΓ
  have work := nonlinear (by omega : 0 < n) hr hd hA hK hR hΓ (remainder_zero hP)
    (fun l hl hn' => by
      have reduced : iteratedFDeriv ℝ l (remainder P (Γ x)) (Γ x) =
          iteratedFDeriv ℝ l P (Γ x) := ignore_linear (-fderiv ℝ P (Γ x)) hP hl
      rw [reduced]
      exact outer l hl hn') inner
  have ider := (Localize.same_derivative eq n).trans
    (ignore_linear M (Q.contDiff.contDiffAt.comp x hRG) hn)
  rw [ider.trans (Q.iteratedFDeriv_comp_left hRG (finite_order n))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Q.norm_compContinuousMultilinearMap_le _) (by positivity : 0 ≤ r^(n-1))) hd.le).trans ?_
  rw [mul_left_comm (r^(n-1)),← mul_assoc]
  exact mul_le_mul fee work (by positivity) ((by positivity : 0 ≤ δ*‖Q‖).trans fee)

/-- The price depends on the two input bounds and the order, not on
the pressure, the inverse, the sample, the radius or the amplitude. -/
def price (A B : ℝ) : ℕ → ℝ
  | 0 => max 1 B
  | n+1 => max (price A B n)
      (B*((Fintype.card (OrderedFinpartition (n+1)) : ℝ)*(A*price A B n^(n+1))))

theorem price_lower (A B : ℝ) (n : ℕ) : max 1 B ≤ price A B n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

/-- Uniform inverse estimate in two independent scales, with only a
germ of the inverse equation. No lower bound on a whole domain is used. -/
theorem weighted {N : ℕ} (hr : 0 < r) (hd : 0 < δ) (hA : 0 ≤ A)
    (hP : ContDiffAt ℝ ∞ P (Γ x)) (hΓ : ContDiffAt ℝ ∞ Γ x)
    (hv : ‖v‖ ≤ 1) (hx : 0 < fderiv ℝ P (Γ x) v) (den : δ ≤ B*fderiv ℝ P (Γ x) v)
    (line : ∀ᶠ y in 𝓝 x, ∃ t : ℝ, Γ y = y + t • v)
    (level : P ∘ Γ =ᶠ[𝓝 x] L)
    (first : δ*‖fderiv ℝ Γ x‖ ≤ B)
    (outer : ∀ l : ℕ, 2 ≤ l → l ≤ N →
      r^(l-1)*‖iteratedFDeriv ℝ l P (Γ x)‖ ≤ A*δ^l) :
    ∀ l : ℕ, 1 ≤ l → l ≤ N →
      δ*(r^(l-1)*‖iteratedFDeriv ℝ l Γ x‖) ≤ price A B N := by
  induction N with
  | zero => intro l hl hn; omega
  | succ N ih =>
    intro l hl hn
    have short := ih (fun j hj hj' => outer j hj (by omega))
    by_cases h : l ≤ N
    · exact (short l hl h).trans (le_max_left _ _)
    have eq : l = N+1 := by omega
    subst l
    by_cases one : N = 0
    · subst N
      rw [Nat.zero_add,Nat.sub_self,pow_zero,one_mul,← norm_iteratedFDeriv_fderiv (n := 0),
        norm_iteratedFDeriv_zero]
      exact first.trans ((le_max_right _ _).trans (price_lower A B 1))
    have hK := (le_max_left _ _).trans (price_lower A B N)
    exact (step_bound (by omega : 2 ≤ N+1) hr hd hA hK hP hΓ hv hx den line level outer
      (fun j hj hj' => short j hj (by omega))).trans (le_max_right _ _)

/-- At the entrance the forward graph is uniformly bounded, but its
normal derivative can be as small as `c*ε^4`. This bound also recovers
the first derivative, without an extra hypothesis on the inverse. -/
theorem entrance {N : ℕ} {c : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (hc : 0 < c) (hA : 0 ≤ A)
    (hP : ContDiffAt ℝ ∞ P (Γ x)) (hΓ : ContDiffAt ℝ ∞ Γ x)
    (hv : ‖v‖ ≤ 1) (floor : c*ε^4 ≤ fderiv ℝ P (Γ x) v)
    (line : ∀ᶠ y in 𝓝 x, ∃ t : ℝ, Γ y = y + t • v)
    (level : P ∘ Γ =ᶠ[𝓝 x] L)
    (outer : ∀ l : ℕ, 1 ≤ l → l ≤ N → ‖iteratedFDeriv ℝ l P (Γ x)‖ ≤ A) :
    ∀ l : ℕ, 1 ≤ l → l ≤ N → ‖iteratedFDeriv ℝ l Γ x‖ ≤
      price A (1+c⁻¹*(A+‖L‖+1)) N / ε^(8*l-4) := by
  intro l hl hn
  have hx := (mul_pos hc (pow_pos he 4)).trans_le floor
  have hp := outer 1 le_rfl (hl.trans hn)
  rw [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero] at hp
  let B := 1+c⁻¹*(A+‖L‖+1)
  have inv : ε^4 * (fderiv ℝ P (Γ x) v)⁻¹ ≤ c⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ hx hc,one_mul,mul_comm]
    exact floor
  have den : ε^4 ≤ B * fderiv ℝ P (Γ x) v := by
    rw [← div_le_iff₀ hx,div_eq_mul_inv]
    refine inv.trans ?_
    unfold B
    linarith only [mul_nonneg (inv_pos.mpr hc).le (add_nonneg hA (norm_nonneg L))]
  have one : ε^4 * ‖fderiv ℝ Γ x‖ ≤ B := by
    apply (mul_le_mul_of_nonneg_left (first_bound hP hΓ hv hx line level)
      (pow_pos he 4).le).trans
    rw [mul_add,mul_one,← mul_assoc]
    have paid := mul_le_mul inv (add_le_add hp (le_refl ‖L‖))
      (by positivity) (inv_pos.mpr hc).le
    unfold B
    linarith only [paid,pow_le_one₀ he.le hu (n := 4),inv_pos.mpr hc]
  have raw (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ N) :
      (ε^8)^(j-1)*‖iteratedFDeriv ℝ j P (Γ x)‖ ≤ A*(ε^4)^j := by
    rw [← pow_mul,← pow_mul,mul_comm A]
    exact mul_le_mul (pow_le_pow_of_le_one he.le hu (by omega : 4*j ≤ 8*(j-1)))
      (outer j (by omega) hj') (norm_nonneg _) (by positivity)
  have bound := weighted (pow_pos he 8) (pow_pos he 4) hA hP hΓ hv hx den line level one raw l hl hn
  rw [← mul_assoc,← pow_mul,← pow_add,show 4+8*(l-1) = 8*l-4 by omega] at bound
  rw [le_div_iff₀ (pow_pos he _),mul_comm]
  exact bound

/-- At later times the normal division is safe. The loss of 17 per
additional derivative pays for `8*l+1` only in orders at least two. -/
theorem collar {N : ℕ} (he : 0 < ε) (hu : ε ≤ 1) (hA : 0 ≤ A)
    (hP : ContDiffAt ℝ ∞ P (Γ x)) (hΓ : ContDiffAt ℝ ∞ Γ x)
    (hv : ‖v‖ ≤ 1) (floor : 1/2 ≤ fderiv ℝ P (Γ x) v)
    (line : ∀ᶠ y in 𝓝 x, ∃ t : ℝ, Γ y = y + t • v)
    (level : P ∘ Γ =ᶠ[𝓝 x] L) (first : ‖fderiv ℝ Γ x‖ ≤ B)
    (outer : ∀ l : ℕ, 2 ≤ l → l ≤ N →
      ‖iteratedFDeriv ℝ l P (Γ x)‖ ≤ A / ε^(8*l+1)) :
    ∀ l : ℕ, 1 ≤ l → l ≤ N → ‖iteratedFDeriv ℝ l Γ x‖ ≤
      price A (max B 2) N / ε^(17*(l-1)) := by
  have hx := (by norm_num : (0:ℝ) < 1/2).trans_le floor
  have den : 1 ≤ max B 2 * fderiv ℝ P (Γ x) v :=
    (by linarith only [floor] : 1 ≤ 2 * fderiv ℝ P (Γ x) v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le)
  have one : 1*‖fderiv ℝ Γ x‖ ≤ max B 2 := by rw [one_mul]; exact first.trans (le_max_left _ _)
  have raw (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ N) :
      (ε^17)^(j-1)*‖iteratedFDeriv ℝ j P (Γ x)‖ ≤ A*(1:ℝ)^j := by
    rw [one_pow,mul_one,← pow_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le hu
      (by omega : 8*j+1 ≤ 17*(j-1))) (norm_nonneg _)).trans
      ((le_div_iff₀ (pow_pos he _)).mp (outer j hj hj'))
  intro l hl hn
  have bound := weighted (pow_pos he 17) zero_lt_one hA hP hΓ hv hx den line level one raw l hl hn
  rw [one_mul,← pow_mul] at bound
  rw [le_div_iff₀ (pow_pos he _),mul_comm]
  exact bound

private theorem projection_bound (hΓ : ContDiffAt ℝ ∞ Γ x) (hL : ‖L‖ ≤ 1)
    (n : ℕ) : ‖iteratedFDeriv ℝ n (L ∘ Γ) x‖ ≤ ‖iteratedFDeriv ℝ n Γ x‖ := by
  rw [L.iteratedFDeriv_comp_left hΓ (finite_order n)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

def axis : Strip.Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- Physical entrance labels: fixing the two angular coordinates is
enough; no formula for the unknown longitudinal inverse is required. -/
theorem entrance_slice {N : ℕ} {c : ℝ} {u : Strip.Point 2}
    {Φ : Strip.Point 2 → ℝ} {G : Strip.Point 2 → Strip.Point 2}
    (he : 0 < ε) (hu : ε ≤ 1) (hc : 0 < c) (hA : 0 ≤ A)
    (hΦ : ContDiffAt ℝ ∞ Φ (G u)) (hG : ContDiffAt ℝ ∞ G u)
    (floor : c*ε^4 ≤ fderiv ℝ Φ (G u) (Pi.single 0 1))
    (fixed : ∀ᶠ y in 𝓝 u, ∀ j : Fin 2, G y j.succ = y j.succ)
    (level : ∀ᶠ y in 𝓝 u, Φ (G y) = y 0)
    (outer : ∀ l : ℕ, 1 ≤ l → l ≤ N → ‖iteratedFDeriv ℝ l Φ (G u)‖ ≤ A) :
    ∀ l : ℕ, 1 ≤ l → l ≤ N →
      let H := price A (1+c⁻¹*(A+‖axis‖+1)) N / ε^(8*l-4)
      ‖iteratedFDeriv ℝ l G u‖ ≤ H ∧ ‖iteratedFDeriv ℝ l (fun y => G y 0) u‖ ≤ H := by
  let e : Strip.Point 2 := Pi.single 0 1
  have hv : ‖e‖ ≤ 1 := by simp [e,Pi.norm_single]
  have line : ∀ᶠ y in 𝓝 u, ∃ t : ℝ, G y = y + t • e := by
    filter_upwards [fixed] with y hy
    refine ⟨G y 0-y 0,?_⟩
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [e]
    · simp [e,hy]
  have hL : ‖axis‖ ≤ 1 := by
    refine axis.opNorm_le_bound zero_le_one ?_
    intro y
    rw [one_mul]
    exact norm_le_pi_norm y 0
  intro l hl hn
  have paid := entrance (L := axis) he hu hc hA hΦ hG hv floor line level outer l hl hn
  exact ⟨paid,(projection_bound hG hL l).trans paid⟩

open PressureRows (Chart db label)
open Divergence (Point)

/-- Specialization to the chart used in the pressure equations, including
the scalar position itself. The constant does not depend on the sample. -/
theorem chart {N : ℕ} {q : Chart} {p : Point → ℝ} {u : Point}
    (he : 0 < ε) (hu : ε ≤ 1) (hA : 0 ≤ A)
    (hp : ContDiffAt ℝ ∞ p (q.graph u)) (hΦ : ContDiffAt ℝ ∞ q.Φ u)
    (floor : 1/2 ≤ fderiv ℝ p (q.graph u) db)
    (level : p ∘ q.graph =ᶠ[𝓝 u] label) (first : ‖fderiv ℝ q.graph u‖ ≤ B)
    (outer : ∀ l : ℕ, 2 ≤ l → l ≤ N →
      ‖iteratedFDeriv ℝ l p (q.graph u)‖ ≤ A / ε^(8*l+1)) :
    ∀ l : ℕ, 1 ≤ l → l ≤ N →
      let H := price A (max B 2) N / ε^(17*(l-1))
      ‖iteratedFDeriv ℝ l q.graph u‖ ≤ H ∧ ‖iteratedFDeriv ℝ l q.Φ u‖ ≤ H := by
  have hΓ : ContDiffAt ℝ ∞ q.graph u :=
    contDiffAt_id.add ((hΦ.sub label.contDiff.contDiffAt).smul contDiffAt_const)
  have hv : ‖db‖ ≤ 1 := by simp [db,Divergence.dx,Cartesian.e,Pi.norm_single]
  have line : ∀ᶠ y in 𝓝 u, ∃ t : ℝ, q.graph y = y + t • db :=
    Eventually.of_forall fun y => ⟨q.Φ y-label y,rfl⟩
  have proj : label ∘ q.graph = q.Φ := by
    funext y
    simp [Chart.graph]
  have hL : ‖label‖ ≤ 1 := by
    refine label.opNorm_le_bound zero_le_one ?_
    intro y
    rw [one_mul]
    exact norm_le_pi_norm y (some 0)
  intro l hl hn
  have paid := collar he hu hA hp hΓ hv floor line level first outer l hl hn
  have coord := projection_bound hΓ hL l
  rw [proj] at coord
  exact ⟨paid,coord.trans paid⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.entrance_slice
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.chart
