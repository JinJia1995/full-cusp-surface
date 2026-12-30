import MHDFourCusp.GeneralMinimum
import Mathlib.Topology.CompactOpen

/-!
# Smooth profile families with common bounded support

The parameter space can be a compact subset of the product of the
magnetic interval and the smooth function space. The only continuity
used for the profile is compact-open continuity of its successive
derivatives. No continuity of the minimizing labels or times is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open scoped ContDiff

theorem compression_jet {φ : ℝ → State} (h : PlaneProfile φ) (b : ℝ)
    (i : Family) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (compression (background b) φ i) x =
      genuine i (background b) *
      magnetosonicRow i (background b) (iteratedDeriv (n+1) φ x) := by
  induction n generalizing x with
  | zero =>
    rw [iteratedDeriv_zero,compression_deriv h,iteratedDeriv_succ,iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih,iteratedDeriv_succ (n := n+1)]
    have hf := (contDiff_infty.mp h.1 (n+2)).differentiable_iteratedDeriv (n+1)
      (by exact_mod_cast Nat.lt_succ_self (n+1))
    exact (((magnetosonicRow i (background b)).hasFDerivAt.comp_hasDerivAt x
      (hf x).hasDerivAt).const_mul _).deriv

theorem compression_supported {φ : ℝ → State} (h : PlaneProfile φ) {D : ℝ}
    (hs : ∀ x, D < |x| → φ x = 0) (b : ℝ) (i : Family) {x : ℝ} (hx : D < |x|) :
    compression (background b) φ i x = 0 := by
  have hz : φ =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_id.abs hx] with y hy
    exact hs y hy
  rw [compression_deriv h,hz.deriv_eq,deriv_const,map_zero,mul_zero]

variable {A : Type*} [TopologicalSpace A] {b : A → ℝ} {φ : A → ℝ → State}
    {a τ : A → Family → ℝ} {D : ℝ}

def jet (h : ∀ p, PlaneProfile (φ p)) (n : ℕ) (p : A) : C(ℝ,State) :=
  ⟨iteratedDeriv n (φ p), (contDiff_infty.mp (h p).1 n).continuous_iteratedDeriv n le_rfl⟩

theorem jet_continuous {h : ∀ p, PlaneProfile (φ p)}
    (hf : ∀ n, Continuous (jet h n)) (n : ℕ) :
    Continuous fun z : A × ℝ => iteratedDeriv n (φ z.1) z.2 :=
  ((hf n).comp continuous_fst).eval continuous_snd

theorem speed_continuous (hb : ∀ p, b p ∈ fields) (hc : Continuous b) (i : Family) :
    Continuous fun p => c (b p) i := by
  rw [continuous_iff_continuousAt]
  intro p
  exact (eigenvalue_smooth i (background_oblique (hb p))).continuousAt.comp (f := background ∘ b)
    (background_smooth.continuous.comp hc).continuousAt

theorem genuine_continuous (hb : ∀ p, b p ∈ fields) (hc : Continuous b) (i : Family) :
    Continuous fun p => genuine i (background (b p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hu := background_oblique (hb p)
  exact (((eigenvalue_smooth i hu).fderiv_right (m := ∞) (by simp)).clm_apply
    (column_smooth i hu)).continuousAt.comp (f := background ∘ b) (background_smooth.continuous.comp hc).continuousAt

theorem row_continuous (hb : ∀ p, b p ∈ fields) (hc : Continuous b) (i : Family) :
    Continuous fun p => magnetosonicRow i (background (b p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact (magnetosonicRow_smooth i (background_oblique (hb p))).continuousAt.comp (f := background ∘ b)
    (background_smooth.continuous.comp hc).continuousAt

theorem compression_continuous (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (i : Family) (n : ℕ) :
    Continuous fun z : A × ℝ =>
      iteratedDeriv n (compression (background (b z.1)) (φ z.1) i) z.2 := by
  simp_rw [compression_jet (h _)]
  exact ((genuine_continuous hb hc i).comp continuous_fst).mul
    (((row_continuous hb hc i).comp continuous_fst).clm_apply (jet_continuous hf (n+1)))

theorem label_bound (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (p : A) (i : Family) : |a p i| ≤ D := by
  by_contra! he
  exact (hm p).negative i |>.ne
    (compression_supported (hm p).profile (hs p) (b p) i he)

theorem label_continuous (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n)) (i : Family) :
    Continuous fun p => a p i := by
  have hp := compression_continuous hb hc (fun p => (hm p).profile) hf i 0
  simp only [iteratedDeriv_zero] at hp
  exact minimizing_label_continuous isCompact_Icc hp
    (fun p => Localization.of_initial_test (hm p) i)
    (fun p => abs_le.mp (label_bound hs hm p i))

theorem rate_continuous (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n)) (i : Family) :
    Continuous fun p => rate (b p) (φ p) i := by
  have hp := compression_continuous hb hc (fun p => (hm p).profile) hf i 0
  simp only [iteratedDeriv_zero] at hp
  have he : ∀ p, rate (b p) (φ p) i =
      -compression (background (b p)) (φ p) i (a p i) :=
    fun p => rate_at (a := a p) i ((hm p).strict i)
  simp_rw [he]
  exact (hp.comp (continuous_id.prodMk (label_continuous hb hc hs hm hf i))).neg

theorem arrival_continuous (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n)) (i : Family) :
    Continuous fun p => τ p i := by
  have hp := compression_continuous hb hc (fun p => (hm p).profile) hf i 0
  simp only [iteratedDeriv_zero] at hp
  have he : ∀ p, τ p i = 1 / (-compression (background (b p)) (φ p) i (a p i)) :=
    fun p => (hm p).time i
  simp_rw [he]
  exact continuous_const.div
    (hp.comp (continuous_id.prodMk (label_continuous hb hc hs hm hf i))).neg
    (fun p => (neg_pos.mpr ((hm p).negative i)).ne')

variable [CompactSpace A]

theorem uniform_margins (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n)) (i : Family) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, i ≠ j → ∀ p,
      2*|τ p i-τ p j| + δ ≤ |c (b p) i*τ p i - c (b p) j*τ p j| := by
  apply eventually_all.mpr
  intro j
  by_cases he : i = j
  · exact Eventually.of_forall fun _ h => (h he).elim
  have ht := arrival_continuous hb hc hs hm hf
  have hv := speed_continuous hb hc
  have h := (((hv i).mul (ht i)).sub ((hv j).mul (ht j))).abs.sub
    ((continuous_const (y := (2:ℝ))).mul ((ht i).sub (ht j)).abs)
  obtain ⟨d,hd,hh⟩ := uniform_positive isCompact_univ h.continuousOn
    (fun p _ => sub_pos.mpr ((hm p).margin i j he))
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  intro _ p
  rw [add_comm]
  exact le_sub_iff_add_le.mp (hδ.2.le.trans (hh p (mem_univ _)))

/-- A common quantitative version of the initial test, including the
quadratic separation needed by the first spacing argument. -/
theorem uniform_test (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    {S : Set ℝ} (hS : IsCompact S) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i p,
      δ ≤ rate (b p) (φ p) i ∧ δ ≤ τ p i ∧ τ p i ≤ 1/δ ∧
      (∀ x, |x-a p i| ≤ δ →
        δ ≤ deriv (deriv (compression (background (b p)) (φ p) i)) x) ∧
      (∀ x ∈ S, δ*|x-a p i|^2 ≤ 1 + τ p i*compression (background (b p)) (φ p) i x) ∧
      ∀ j, i ≠ j → 2*|τ p i-τ p j| + δ ≤ |c (b p) i*τ p i - c (b p) j*τ p j| := by
  apply eventually_all.mpr
  intro i
  have hd := compression_continuous hb hc (fun p => (hm p).profile) hf i
  have h₀ := hd 0
  have h₂ := hd 2
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h₀ h₂
  have ha := label_continuous hb hc hs hm hf i
  have ht := arrival_continuous hb hc hs hm hf i
  obtain ⟨d,r,hd',hr,hb'⟩ := uniform_curvature ha h₂ (fun p => (hm p).curvature i)
  obtain ⟨η,hη,hq⟩ := uniform_quadratic hS ha ht h₀ h₂
    (fun p => Localization.of_initial_test (hm p) i)
  obtain ⟨k,hk,hk'⟩ := uniform_positive isCompact_univ
    (rate_continuous hb hc hs hm hf i).continuousOn (by
      intro p _
      rw [rate_at (a := a p) i ((hm p).strict i)]
      exact neg_pos.mpr ((hm p).negative i))
  obtain ⟨t,ht',ht₀⟩ := uniform_positive isCompact_univ ht.continuousOn
    (fun p _ => (hm p).time_pos i)
  filter_upwards [Ioo_mem_nhdsGT hd',Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT hη,
    Ioo_mem_nhdsGT hk,Ioo_mem_nhdsGT ht',uniform_margins hb hc hs hm hf i]
    with δ h₁ h₂' h₃ h₄ h₅ hgap
  intro p
  have hmin := h₄.2.le.trans (hk' p (mem_univ _))
  refine ⟨hmin,h₅.2.le.trans (ht₀ p (mem_univ _)),?_,?_,?_,fun j he => hgap j he p⟩
  · rw [(hm p).time i,← rate_at (a := a p) i ((hm p).strict i)]
    exact one_div_le_one_div_of_le h₄.1 hmin
  · intro x hx
    exact h₁.2.le.trans (hb' p x (hx.trans h₂'.2.le))
  · intro x hx
    exact (mul_le_mul_of_nonneg_right h₃.2.le (sq_nonneg _)).trans (hq p x hx)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.compression_jet
#print axioms MHDFourCusp.MHD.General.label_continuous
#print axioms MHDFourCusp.MHD.General.rate_continuous
#print axioms MHDFourCusp.MHD.General.arrival_continuous
#print axioms MHDFourCusp.MHD.General.uniform_test
