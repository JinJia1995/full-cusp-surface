import MHDFourCusp.PhysicalDerivatives

/-!
# Taking a trace on a moving upper graph

The restart constants must be uniform over the graph, even where the graph
extends out to arbitrarily large spatial positions. The chain rule below
only uses positive order derivatives of its height.
-/

set_option autoImplicit false
namespace MHDFourCusp.Physical
open Set Filter Topology
open scoped ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M C x : ℝ} {n : ℕ}

private theorem order_le (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞)))

theorem deriv_smooth {f : ℝ → E} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem product_bound {f : ℝ → ℝ} {g : ℝ → E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (hM : 0 ≤ M)
    (hb : ∀ k ≤ n, ‖iteratedDeriv k f x‖ ≤ M)
    (hc : ∀ k ≤ n, ‖iteratedDeriv k g x‖ ≤ C) :
    ‖iteratedDeriv n (fun y => f y • g y) x‖ ≤ 2^n * M * C := by
  induction n generalizing f g with
  | zero =>
    rw [iteratedDeriv_zero,norm_smul,pow_zero,one_mul]
    simpa only [iteratedDeriv_zero] using mul_le_mul (hb 0 le_rfl) (hc 0 le_rfl)
      (norm_nonneg _) hM
  | succ n ih =>
    have hd : deriv (fun y => f y • g y) =ᶠ[𝓝 x]
        (fun y => f y • deriv g y) + (fun y => deriv f y • g y) := by
      filter_upwards [hf,hg] with y h₁ h₂
      exact deriv_smul (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
    have h₁ := ih hf (hg.mono fun _ h => deriv_smooth h)
      (fun k hk => hb k (Nat.le_succ_of_le hk))
      (fun k hk => by rw [← iteratedDeriv_succ']; exact hc _ (Nat.succ_le_succ hk))
    have h₂ := ih (hf.mono fun _ h => deriv_smooth h) hg
      (fun k hk => by rw [← iteratedDeriv_succ']; exact hb _ (Nat.succ_le_succ hk))
      (fun k hk => hc k (Nat.le_succ_of_le hk))
    rw [iteratedDeriv_succ',hd.iteratedDeriv_eq n,
      iteratedDeriv_add ((hf.self_of_nhds.smul (deriv_smooth hg.self_of_nhds)).of_le (order_le n))
        (((deriv_smooth hf.self_of_nhds).smul hg.self_of_nhds).of_le (order_le n))]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by rw [pow_succ]; ring))

abbrev Point := ℝ × ℝ

def along (U : Point → E) (R : ℝ → ℝ) (x : ℝ) := U (R x,x)
def partialDeriv (U : Point → E) (v : Point) (p : Point) := fderiv ℝ U p v

theorem partial_bound {U : Point → E} {v p : Point} (hs : ContDiffAt ℝ ∞ U p)
    (hv : ‖v‖ = 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (partialDeriv U v) p‖ ≤ ‖iteratedFDeriv ℝ (k+1) U p‖ := by
  let e := ContinuousLinearMap.apply ℝ E v
  change ‖iteratedFDeriv ℝ k (e ∘ fderiv ℝ U) p‖ ≤ _
  rw [e.iteratedFDeriv_comp_left (hs.fderiv_right (m := ∞) (by simp)) (order_le k),
    ← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) ?_
  intro w
  let A := iteratedFDeriv ℝ k (fderiv ℝ U) p
  change ‖A w v‖ ≤ _
  exact ((A w).le_opNorm v).trans (by rw [hv,mul_one]; exact A.le_opNorm w)

theorem trace_rule {U : Point → E} {R : ℝ → ℝ} (hr : ContDiff ℝ ∞ R)
    (hu : ∀ᶠ z in 𝓝 (R x,x), ContDiffAt ℝ ∞ U z) :
    deriv (along U R) =ᶠ[𝓝 x]
      (fun y => deriv R y • along (partialDeriv U (1,0)) R y) + along (partialDeriv U (0,1)) R := by
  have hs := hr.continuous.prodMk continuous_id
  filter_upwards [(hs.tendsto x).eventually hu] with y hy
  have h := (hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t => (R t,t)) y
    (((hr.differentiable (by simp)) y).hasDerivAt.prodMk (hasDerivAt_id' y))
  have he : ((deriv R y,1) : Point) = deriv R y • ((1,0):Point) + (0,1) := by ext <;> simp
  rw [he,map_add,map_smul] at h
  exact h.deriv

def traceCost (M C : ℝ) : ℕ → ℝ
  | 0 => C
  | n+1 => (2^n * M + 1) * traceCost M C n

theorem traceCost_nonneg (hM : 0 ≤ M) (hC : 0 ≤ C) (n : ℕ) : 0 ≤ traceCost M C n := by
  induction n with
  | zero => exact hC
  | succ n ih => rw [traceCost]; positivity

theorem trace_bounds {U : Point → E} {R : ℝ → ℝ} (hr : ContDiff ℝ ∞ R)
    (hu : ∀ᶠ z in 𝓝 (R x,x), ContDiffAt ℝ ∞ U z)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hb : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedDeriv k R x‖ ≤ M)
    (hc : ∀ k ≤ n, ‖iteratedFDeriv ℝ k U (R x,x)‖ ≤ C) :
    ∀ k ≤ n, ‖iteratedDeriv k (along U R) x‖ ≤ traceCost M C n := by
  induction n generalizing U with
  | zero =>
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk,iteratedDeriv_zero,traceCost]
    simpa only [norm_iteratedFDeriv_zero] using hc 0 le_rfl
  | succ n ih =>
    have hn := traceCost_nonneg hM hC n
    have hb' := fun k hk (hk' : k ≤ n) => hb k hk (Nat.le_succ_of_le hk')
    have partial_reg (v : Point) : ∀ᶠ z in 𝓝 (R x,x), ContDiffAt ℝ ∞ (partialDeriv U v) z :=
      hu.mono fun _ hz => (hz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have partial_line (v : Point) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (along (partialDeriv U v) R) y := by
      have ht := hr.prodMk contDiff_id
      filter_upwards [(ht.continuous.tendsto x).eventually (partial_reg v)] with y hy
      exact hy.comp (f := fun t => (R t,t)) y ht.contDiffAt
    have bound (v : Point) (hv : ‖v‖ = 1) :=
      ih (partial_reg v) hb' (fun k hk =>
        (partial_bound hu.self_of_nhds hv k).trans (hc _ (Nat.succ_le_succ hk)))
    intro k hk
    rcases (Nat.le_succ_iff.mp hk) with hl | rfl
    · refine (ih hu hb' (fun k h => hc k (Nat.le_succ_of_le h)) k hl).trans ?_
      rw [traceCost]
      exact le_mul_of_one_le_left hn (le_add_of_nonneg_left (by positivity))
    have h₁ := product_bound (f := deriv R)
      (Eventually.of_forall fun _ => deriv_smooth hr.contDiffAt) (partial_line (1,0)) hM
      (fun k h => by rw [← iteratedDeriv_succ']; exact hb _ (by omega) (by omega))
      (bound (1,0) (by simp [Prod.norm_def]))
    have h₂ := bound (0,1) (by simp [Prod.norm_def]) n le_rfl
    have ht := (deriv_smooth hr.contDiffAt).smul (partial_line (1,0)).self_of_nhds
    rw [iteratedDeriv_succ',(trace_rule hr hu).iteratedDeriv_eq n,
      iteratedDeriv_add (ht.of_le (order_le n)) ((partial_line (0,1)).self_of_nhds.of_le (order_le n))]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by rw [traceCost]; ring))

end
end MHDFourCusp.Physical
