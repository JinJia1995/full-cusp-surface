import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Taylor

open Set Filter
open scoped ContDiff Topology

namespace Cusp.TerminalFiber

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives continued independently to terminal time agree with the
derivatives of the terminal fiber. No derivative at the time endpoint is used. -/
theorem hasDerivAt_limit_jet {L : Filter ι} [NeBot L] {I : Set ℝ} (hI : IsOpen I)
    {F : ℕ → ι → ℝ → E} {G : ℕ → ℝ → E} {m : ℕ}
    (hlim : ∀ k ≤ m, TendstoUniformlyOn (F k) (G k) L I)
    (hderiv : ∀ k < m, ∀ᶠ t in L, ∀ a ∈ I, HasDerivAt (F k t) (F (k + 1) t a) a) :
    ∀ k < m, ∀ a ∈ I, HasDerivAt (G k) (G (k + 1) a) a := by
  intro k hk a ha
  exact hasDerivAt_of_tendstoUniformlyOn hI (hlim (k + 1) hk) (hderiv k hk)
    (fun x hx => (hlim k hk.le).tendsto_at hx) ha

/-- A verified derivative chain on an open fiber gives finite smoothness. -/
theorem contDiffOn_of_deriv_chain {I : Set ℝ} (hI : IsOpen I) {G : ℕ → ℝ → E}
    {m : ℕ} (hcont : ∀ k ≤ m, ContinuousOn (G k) I)
    (hderiv : ∀ k < m, ∀ a ∈ I, HasDerivAt (G k) (G (k + 1) a) a) :
    ContDiffOn ℝ (m : ℕ∞) (G 0) I := by
  induction m generalizing G with
  | zero =>
      exact contDiffOn_zero.mpr (hcont 0 le_rfl)
  | succ m ih =>
      change ContDiffOn ℝ (((m : ℕ∞) : WithTop ℕ∞) + 1) (G 0) I
      rw [contDiffOn_succ_iff_deriv_of_isOpen hI]
      refine ⟨fun a ha => (hderiv 0 (Nat.zero_lt_succ _) a ha).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · simp
      · apply (contDiffOn_congr (fun a ha => (hderiv 0 (Nat.zero_lt_succ _) a ha).deriv)).mpr
        exact ih (G := fun k => G (k + 1))
          (fun k hk => hcont (k + 1) (Nat.succ_le_succ hk))
          (fun k hk => hderiv (k + 1) (Nat.succ_lt_succ hk))

/-- Smoothness of the terminal fiber follows from uniform convergence of all
longitudinal jets through the requested order. -/
theorem contDiffOn_limit_jet {L : Filter ι} [NeBot L] {I : Set ℝ} (hI : IsOpen I)
    {F : ℕ → ι → ℝ → E} {G : ℕ → ℝ → E} {m : ℕ}
    (hlim : ∀ k ≤ m, TendstoUniformlyOn (F k) (G k) L I)
    (hcont : ∀ k ≤ m, ∀ᶠ t in L, ContinuousOn (F k t) I)
    (hderiv : ∀ k < m, ∀ᶠ t in L, ∀ a ∈ I, HasDerivAt (F k t) (F (k + 1) t a) a) :
    ContDiffOn ℝ (m : ℕ∞) (G 0) I :=
  contDiffOn_of_deriv_chain hI (fun k hk => (hlim k hk).continuousOn (hcont k hk))
    (hasDerivAt_limit_jet hI hlim hderiv)

/-- The terminal jets are the usual iterated derivatives on an open interval. -/
theorem iteratedDerivWithin_of_deriv_chain {I : Set ℝ} (hI : IsOpen I)
    {G : ℕ → ℝ → E} {m : ℕ}
    (hderiv : ∀ k < m, ∀ a ∈ I, HasDerivAt (G k) (G (k + 1) a) a) :
    ∀ k ≤ m, ∀ a ∈ I, iteratedDerivWithin k (G 0) I a = G k a := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      intro hk a ha
      rw [iteratedDerivWithin_succ, derivWithin_of_isOpen hI ha]
      have he : iteratedDerivWithin k (G 0) I =ᶠ[𝓝 a] G k :=
        (show ∀ᶠ x in 𝓝 a, x ∈ I from hI.mem_nhds ha).mono (fun x hx => ih (Nat.le_of_succ_le hk) x hx)
      exact ((hderiv k hk a ha).congr_of_eventuallyEq he).deriv

open Asymptotics in
/-- One additional terminal derivative supplies a two-sided Taylor big-O
remainder. The last Taylor monomial is kept in the error explicitly. -/
theorem taylor_remainder_of_one_more_jet {I : Set ℝ} (hI : IsOpen I)
    (hconv : Convex ℝ I) {a : ℝ} (ha : a ∈ I)
    {f : ℝ → E} {k : ℕ} (hf : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) f I) :
    (fun x => f x - taylorWithinEval f k I a x) =O[𝓝 a] (fun x => (x - a) ^ (k + 1)) := by
  have hn : 𝓝[I] a = 𝓝 a := nhdsWithin_eq_nhds.mpr (hI.mem_nhds ha)
  have h := taylor_isLittleO hconv ha hf
  rw [hn] at h
  let c : E := (((k + 1 : ℝ) * k.factorial)⁻¹) • iteratedDerivWithin (k + 1) f I a
  have hc : (fun x : ℝ => ((x - a) ^ (k + 1)) • c) =O[𝓝 a] (fun x => (x - a) ^ (k + 1)) :=
    IsBigO.of_bound ‖c‖ (Eventually.of_forall (fun x => by rw [norm_smul, mul_comm]))
  convert h.isBigO.add hc using 1
  funext x
  simp only [Pi.add_apply, taylorWithinEval_succ, c, smul_smul]
  rw [mul_comm ((x - a) ^ (k + 1)) _]
  abel

open Asymptotics in
/-- The terminal position has a cubic leading term at a zero of spacing
where its first longitudinal spacing derivative vanishes. -/
theorem position_cubic_remainder {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    {a : ℝ} (ha : a ∈ I) {P : ℕ → ℝ → ℝ}
    (hcont : ∀ j ≤ 4, ContinuousOn (P j) I)
    (hderiv : ∀ j < 4, ∀ x ∈ I, HasDerivAt (P j) (P (j + 1) x) x)
    (h1 : P 1 a = 0) (h2 : P 2 a = 0) :
    (fun x => P 0 x - P 0 a - (P 3 a / 6) * (x - a)^3) =O[𝓝 a]
      (fun x => (x - a)^4) := by
  have h := taylor_remainder_of_one_more_jet (k := 3) hI hconv ha
    (contDiffOn_of_deriv_chain hI hcont hderiv)
  convert h using 1
  funext x
  have hj := iteratedDerivWithin_of_deriv_chain hI hderiv
  simp only [show (3 : ℕ) = 2 + 1 by rfl, taylorWithinEval_succ, taylor_within_zero_eval,
    hj 1 (by decide) a ha, hj 2 (by decide) a ha, hj 3 (by decide) a ha, h1, h2,
    smul_eq_mul, mul_zero, add_zero]
  norm_num [Nat.factorial]
  ring

open Asymptotics in
/-- If the terminal state has two continuous longitudinal derivatives, the
linear term has a quadratic error on both sides of the terminal label. -/
theorem state_linear_remainder {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    {a : ℝ} (ha : a ∈ I) {U : ℕ → ℝ → E}
    (hcont : ∀ j ≤ 2, ContinuousOn (U j) I)
    (hderiv : ∀ j < 2, ∀ x ∈ I, HasDerivAt (U j) (U (j + 1) x) x) :
    (fun x => U 0 x - U 0 a - (x - a) • U 1 a) =O[𝓝 a]
      (fun x => (x - a)^2) := by
  have h := taylor_remainder_of_one_more_jet (k := 1) hI hconv ha
    (contDiffOn_of_deriv_chain hI hcont hderiv)
  convert h using 1
  funext x
  have hj := iteratedDerivWithin_of_deriv_chain hI hderiv
  rw [show (1 : ℕ) = 0 + 1 by rfl, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [zero_add, Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, one_mul, inv_one,
    pow_one, hj 1 (by decide) a ha, sub_add_eq_sub_sub]

/-- The lower quadratic bound already available for the limiting spacing
implies a strictly positive second derivative when terminal jets are compatible. -/
theorem spacing_jets_at_zero {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    {a c : ℝ} (ha : a ∈ I) (hc : 0 < c) {J : ℕ → ℝ → ℝ}
    (hcont : ∀ j ≤ 3, ContinuousOn (J j) I)
    (hderiv : ∀ j < 3, ∀ x ∈ I, HasDerivAt (J j) (J (j+1) x) x)
    (hz : J 0 a = 0) (hlower : ∀ᶠ x in 𝓝 a, c * (x-a)^2 ≤ J 0 x) :
    J 1 a = 0 ∧ 2*c ≤ J 2 a := by
  have hmin : IsLocalMin (J 0) a := by
    filter_upwards [hlower] with x hx
    exact hz.trans_le ((mul_nonneg hc.le (sq_nonneg _)).trans hx)
  have h1 := hmin.hasDerivAt_eq_zero (hderiv 0 (by decide) a ha)
  refine ⟨h1, ?_⟩
  have h := taylor_remainder_of_one_more_jet (k := 2) hI hconv ha
    (contDiffOn_of_deriv_chain hI hcont hderiv)
  have hj := iteratedDerivWithin_of_deriv_chain hI hderiv
  have hpoly (x : ℝ) : taylorWithinEval (J 0) 2 I a x = (J 2 a / 2) * (x-a)^2 := by
    rw [show (2 : ℕ) = (1+1 : ℕ) by rfl, taylorWithinEval_succ,
      show (1 : ℕ) = 0+1 by rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [zero_add, hj 1 (by decide) a ha, hj 2 (by decide) a ha, h1,
      hz, smul_eq_mul, mul_zero, add_zero, zero_add]
    norm_num [Nat.factorial]
    ring
  obtain ⟨C,hC,herr⟩ := h.exists_pos
  have hn : (𝓝[>] a : Filter ℝ) ≤ 𝓝 a := nhdsWithin_le_nhds
  by_contra! hnot
  have hgap : 0 < c-J 2 a/2 := by linarith
  have hsmall : ∀ᶠ x in 𝓝 a, |x-a| < (c-J 2 a/2)/C := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      (Metric.ball_mem_nhds a (div_pos hgap hC))
  have hev : ∀ᶠ x in 𝓝[>] a,
      c*(x-a)^2 ≤ J 0 x ∧ ‖J 0 x - taylorWithinEval (J 0) 2 I a x‖ ≤ C*‖(x-a)^3‖ ∧
      |x-a| < (c-J 2 a/2)/C ∧ a < x := by
    filter_upwards [hn hlower, hn herr.bound, hn hsmall,
      (show ∀ᶠ x in 𝓝[>] a, a < x from self_mem_nhdsWithin)] with x h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨x,hl,he,hs,ha'⟩ := hev.exists
  have hd : 0 < x-a := sub_pos.mpr ha'
  rw [Real.norm_eq_abs, hpoly, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd.le _)] at he
  rw [abs_of_pos hd] at hs
  have hlt := (lt_div_iff₀ hC).mp hs
  have hb := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hd)
  have hmon := (abs_le.mp he).2
  nlinarith only [hl,hb,hmon]

end Cusp.TerminalFiber
#print axioms Cusp.TerminalFiber.hasDerivAt_limit_jet
#print axioms Cusp.TerminalFiber.contDiffOn_limit_jet
#print axioms Cusp.TerminalFiber.iteratedDerivWithin_of_deriv_chain
#print axioms Cusp.TerminalFiber.taylor_remainder_of_one_more_jet
#print axioms Cusp.TerminalFiber.position_cubic_remainder
#print axioms Cusp.TerminalFiber.state_linear_remainder
#print axioms Cusp.TerminalFiber.spacing_jets_at_zero
