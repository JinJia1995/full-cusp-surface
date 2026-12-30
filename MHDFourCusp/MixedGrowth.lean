import MHDFourCusp.MixedChart

/-!
# Strong variables at the highest label order

At order q we measure the maximum of 1, the absolute value of
the q-th label derivative of J, and that of v divided by ε.
This normalization keeps the equations linear in a single unknown
size. The lower orders already have uniform bounds.

We compare the norm with a strict exponential upper barrier. Only
the interval length times ε occurs in the exponential.
-/
set_option autoImplicit false
namespace MHDFourCusp.Mixed
open Set Filter Topology
open scoped ContDiff
noncomputable section

theorem comparison {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {r t y C D ε L : ℝ}
    (hd : ∀ x ∈ Icc r t, HasDerivAt f (f' x) x)
    (h₀ : ‖f r‖ ≤ D) (hD : 0 < D)
    (hb : ∀ x ∈ Ico r t, ‖f' x‖ ≤ C*ε*‖f x‖)
    (hc : 0 ≤ C) (he : 0 < ε) (hl : t-r ≤ L/ε)
    (hy : y ∈ Icc r t) : ‖f y‖ ≤ D*Real.exp ((C+1)*L) := by
  let a := (C+1)*ε
  let g := fun x => D * Real.exp (a*(x-r))
  have hder (x : ℝ) : HasDerivAt g (a * g x) x := by
    convert ((((hasDerivAt_id' x).sub_const r).const_mul a).exp.const_mul D) using 1
    unfold g
    ring
  have hv : ‖f y‖ ≤ g y := by
    refine image_le_of_liminf_slope_right_lt_deriv_boundary (f := fun x => ‖f x‖)
      (f' := fun x => ‖f' x‖) (B := g) (B' := fun x => a*g x)
      (fun x hx => (hd x hx).continuousAt.norm.continuousWithinAt)
      (fun x hx _ hr => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt.liminf_right_slope_norm_le hr)
      (by simpa [g] using h₀) hder ?_ hy
    intro x hx h
    refine (hb x hx).trans_lt ?_
    change ‖f x‖ = g x at h
    rw [h]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (lt_add_one C) he) (mul_pos hD (Real.exp_pos _))
  refine hv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD.le)
  rw [show a = _ from rfl,mul_assoc,mul_comm ε]
  exact mul_le_mul_of_nonneg_left
    ((le_div_iff₀ he).mp ((sub_le_sub_right hy.2 r).trans hl)) (by positivity)

variable {c : Parameters} {q m : ℕ}

namespace Site

def triple (q : ℕ) (s : Site c) (u : ℝ) : ℝ × ℝ × ℝ :=
  (1,label q s.J (u,s.a),label q s.v (u,s.a)/s.ε)

def rate (q : ℕ) (s : Site c) (u : ℝ) : ℝ × ℝ × ℝ :=
  (0,time (label q s.J) (u,s.a),time (label q s.v) (u,s.a)/s.ε)

def size (q : ℕ) (s : Site c) := ‖triple q s s.y‖

theorem components (q : ℕ) (s : Site c) :
    1 ≤ size q s ∧ |label q s.J (pt s)| ≤ size q s ∧
    |label q s.v (pt s)| ≤ size q s * s.ε := by
  have h := norm_prod_le_iff.mp (le_refl (size q s))
  have ht := norm_prod_le_iff.mp h.2
  have h₁ : ‖(1:ℝ)‖ ≤ size q s := h.1
  rw [norm_one] at h₁
  have h₂ : ‖label q s.J (pt s)‖ ≤ size q s := ht.1
  have h₃ : ‖label q s.v (pt s)/s.ε‖ ≤ size q s := ht.2
  rw [Real.norm_eq_abs] at h₂ h₃
  rw [abs_div,abs_of_pos s.pos,div_le_iff₀ s.pos] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem initial (s : Site c) (hq : q ≤ c.N) :
    ‖triple q s s.r‖ ≤ c.I+1 := by
  simp only [triple,norm_prod_le_iff,norm_one,Real.norm_eq_abs]
  refine ⟨le_add_of_nonneg_left c.initial,
    (s.entry.spacing q hq).trans (le_add_of_nonneg_right zero_le_one),?_⟩
  rw [abs_div,abs_of_pos s.pos,div_le_iff₀ s.pos]
  exact (s.entry.amplitude q hq).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) s.pos.le)

theorem derivative (q : ℕ) (s : Site c) (u) (hu : u ∈ Icc s.r s.t) :
    HasDerivAt (triple q s) (rate q s u) u := by
  let w := s.move hu
  have hj := ((w.smooth_J.labels q).here.differentiableAt (by simp)).hasFDerivAt
  have hv := ((w.smooth_v.labels q).here.differentiableAt (by simp)).hasFDerivAt
  have hp := (hasDerivAt_id' u).prodMk (hasDerivAt_const u s.a)
  exact (hasDerivAt_const u (1:ℝ)).prodMk
    ((hj.comp_hasDerivAt u hp).prodMk ((hv.comp_hasDerivAt u hp).div_const s.ε))

end Site


/-- Include the top pair in the bound with its instantaneous norm
as multiplier. All lower orders were bounded with multiplier one. -/
theorem Strong.weighted (h : Strong c q 0 (fun _ => 1)) :
    Strong c (q+1) 0 (Site.size (q+1)) := by
  have h₁ (s : Site c) := (Site.components (q+1) s).1
  refine ⟨(h.J.mono h₁).adjoin zero_le_one ?_,
    (h.v.mono (fun s => mul_le_mul_of_nonneg_right (h₁ s) s.pos.le)).adjoin zero_le_one ?_⟩
  · intro s
    rw [one_mul]
    exact (Site.components _ _).2.1
  · intro s
    rw [one_mul]
    exact (Site.components _ _).2.2

theorem rate_bound (h : Regular c q 0) (hs : Strong c q 0 (Site.size q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Site c) u, u ∈ Icc s.r s.t →
      ‖Site.rate q s u‖ ≤ C * s.ε * ‖Site.triple q s u‖ := by
  obtain ⟨hj,hv⟩ := h.strong_time hs
  obtain ⟨A,ha,ha'⟩ := hj.top
  obtain ⟨B,hb,hb'⟩ := hv.top
  refine ⟨max A B,le_max_of_le_left ha,?_⟩
  intro s u hu
  let w := s.move hu
  have hJ := ha' w
  have hV := hb' w
  rw [part,Commuted.T_zero,← (commute w.smooth_J q).eq_of_nhds] at hJ
  rw [part,Commuted.T_zero,← (commute w.smooth_v q).eq_of_nhds] at hV
  have hε := w.pos
  have hn : 0 ≤ Site.size q w := norm_nonneg _
  change ‖((0:ℝ),time (label q w.J) (pt w),time (label q w.v) (pt w)/w.ε)‖ ≤
    max A B * w.ε * Site.size q w
  simp only [norm_prod_le_iff,norm_zero,Real.norm_eq_abs]
  refine ⟨by positivity,hJ.trans ?_,?_⟩
  · rw [mul_comm (Site.size q w),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le) hn
  · rw [abs_div,abs_of_pos hε,div_le_iff₀ hε]
    refine hV.trans ?_
    calc
      _ ≤ B * (Site.size q w * w.ε * w.ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w.η_le (by positivity)) hb
      _ = B * w.ε * Site.size q w * w.ε := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem Strong.close (h : Strong c q 0 (fun _ => 1)) (hr : Regular c (q+1) 0)
    (hq : q+1 ≤ c.N) : Strong c (q+1) 0 (fun _ => 1) := by
  obtain ⟨C,hc,hb⟩ := rate_bound hr h.weighted
  have hi := c.initial
  let D := (c.I+1) * Real.exp ((C+1)*c.L)
  have hd : 0 ≤ D := by unfold D; positivity
  have he (s : Site c) : Site.size (q+1) s ≤ D :=
    comparison (Site.derivative _ s) (s.initial hq) (by positivity)
      (fun y hy => hb s y (Ico_subset_Icc_self hy)) hc s.pos s.length s.here
  refine ⟨h.J.adjoin hd ?_,h.v.adjoin hd ?_⟩
  · intro s
    rw [mul_one]
    exact (Site.components _ _).2.1.trans (he s)
  · intro s
    rw [one_mul]
    exact (Site.components _ _).2.2.trans (mul_le_mul_of_nonneg_right (he s) s.pos.le)

/-- First increase the label order. Recover the weak waves and all
coefficients using the preceding rectangle, solve the two ordinary
differential equations at pure label order, and then increase time. -/
theorem cell (c : Parameters) (hq : q+m ≤ c.N) : Cell c q m := by
  induction q generalizing m with
  | zero => exact pure c (by omega)
  | succ q ih =>
    have hr (n : ℕ) (hn : q+1+n ≤ c.N) : Regular c (q+1) n :=
      (ih (m := n+1) (by omega)).raise
    induction m with
    | zero =>
      have h₀ := hr 0 hq
      exact ⟨h₀,(ih (m := 0) (by omega)).strong.close h₀ (by omega)⟩
    | succ m inner => exact (inner (by omega)).extend (hr _ hq)

end
end MHDFourCusp.Mixed
