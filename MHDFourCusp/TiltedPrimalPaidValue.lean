import MHDFourCusp.TiltedPrimalSource
import MHDFourCusp.TiltedCurlScaled
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The value pair uses the unweighted terms of the physical density.
Its time word of length one also controls the undifferentiated source,
so clock derivatives do not create an additive forcing. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D dy HasD)
open Divergence (dt)
open scoped ContDiff RealInnerProductSpace

theorem primal_jet_pair {q : Chart} {F : Point → Point} {x : Point}
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hΦ : ContDiffAt ℝ ∞ (q.Φ ∘ F) x) (α : Word) :
    jet α (nativeValue q ∘ F) x =
      ((pulledStateJet q F α x).1, pulledPositionJet q F α x) := by
  have hP : ContDiffAt ℝ ∞ (nativeValue q ∘ F) x := hz.fst.prodMk hΦ
  apply Prod.ext
  · exact (jet_linear hP (ContinuousLinearMap.fst ℝ State ℝ) α).symm.trans
      (jet_linear hz (ContinuousLinearMap.fst ℝ State _) α)
  · exact (jet_linear hP (ContinuousLinearMap.snd ℝ State ℝ) α).symm

private theorem primal_pair_sq (ε : ℝ) (w : Q) (p : ℝ) :
    ‖(w.1,p)‖^2 ≤ StripNorm.base (SmallDensity.scaled ε w) p := by
  have ha := Equivalence.sq_nonnegative (SmallDensity.scaled ε w).2.1.2
  rw [Prod.norm_def,Real.norm_eq_abs]
  change max ‖w.1‖ |p| ^ 2 ≤ ‖w.1‖^2 + p^2 +
    (SmallDensity.scaled ε w).2.1.1^2 + Equivalence.sq (SmallDensity.scaled ε w).2.1.2
  rcases le_total ‖w.1‖ |p| with h | h
  · rw [max_eq_right h,sq_abs]
    linarith only [sq_nonneg ‖w.1‖,sq_nonneg (SmallDensity.scaled ε w).2.1.1,ha]
  · rw [max_eq_left h]
    linarith only [sq_nonneg p,sq_nonneg (SmallDensity.scaled ε w).2.1.1,ha]

theorem primal_jet_size (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (ε m : ℝ)
    (hm : 0 < m) (hJ : 0 ≤ q.J (F x)) (ha : 0 < α.length) (hn : α.length ≤ N)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hΦ : ContDiffAt ℝ ∞ (q.Φ ∘ F) x) :
    m ^ power α * ‖jet α (nativeValue q ∘ F) x‖ ≤ pulledScaledSize q F ε N m x := by
  have hterm := Finset.single_le_sum
    (f := fun β => m^(2 * power β) * pulledScaledRaw q F ε N β x)
    (fun β _ => mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ)))
    (positive_mem ha hn)
  have hsq : (m ^ power α * ‖jet α (nativeValue q ∘ F) x‖)^2 ≤
      pulledScaledDensity q F ε N m x := by
    rw [mul_pow,sq_weight hm.le,primal_jet_pair hz hΦ]
    exact (mul_le_mul_of_nonneg_left ((primal_pair_sq ε _ _).trans
      (StripNorm.base_le _ _ hJ)) (Real.rpow_nonneg hm.le _)).trans hterm
  exact (Real.le_sqrt (mul_nonneg (Real.rpow_nonneg hm.le _) (norm_nonneg _))
    ((sq_nonneg _).trans hsq)).mpr hsq

theorem primal_zero_source (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (N : ℕ) (ε m : ℝ)
    (hN : 0 < N) (hm : 0 < m) (hJ : 0 ≤ q.J (affineClock t d₀ g x))
    (ht : t dt = 1) (hy : t (dy 0) = 0)
    (hv : q.Valid (affineClock t d₀ g x))
    (hc : ContinuousAt (affineClock t d₀ g) x)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hΦ : ContDiffAt ℝ ∞ (q.Φ ∘ affineClock t d₀ g) x) :
    let F := affineClock t d₀ g
    |g x| * ‖nativeRhs q (F x)‖ ≤ pulledScaledSize q F ε N m x := by
  intro F
  have ht₀ : jet [none] (nativeValue q ∘ F) x = g x • nativeRhs q (F x) :=
    (actual_affine_clock_value_germs q t d₀ g x 0 ht hy hc hv hg).1.self_of_nhds
  have hp : power [none] = 0 := by
    rw [power_eq,max_eq_left]
    have hd := degree_hi [none]
    norm_num at hd
    linarith
  have hh := primal_jet_size q F x [none] N ε m hm hJ (by simp) hN hz hΦ
  rwa [hp,Real.rpow_zero,one_mul,ht₀,norm_smul,Real.norm_eq_abs] at hh

private theorem primal_norm_sq_hasD {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Point → E} {x : Point} (h : DifferentiableAt ℝ f x) :
    HasD x dt (fun y => ‖f y‖^2) (2 * ⟪f x,D dt f x⟫) := by
  have hn := h.hasFDerivAt.norm_sq
  refine ⟨hn.differentiableAt,?_⟩
  rw [D,hn.fderiv,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
  simp only [D,innerSL_apply,two_smul,two_mul]

private theorem primal_sq_pair {f : Point → State} {p : Point → ℝ} {x : Point}
    (hf : DifferentiableAt ℝ f x) (hp : DifferentiableAt ℝ p x) :
    |D dt (fun y => ‖f y‖^2 + (p y)^2) x| ≤
      4 * ‖(f x,p x)‖ * ‖(D dt f x,D dt p x)‖ := by
  have hd := ((primal_norm_sq_hasD hf).add (primal_norm_sq_hasD hp)).value
  simp only [Real.norm_eq_abs,sq_abs] at hd
  rw [hd,Prod.norm_def,Prod.norm_def]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := (abs_real_inner_le_norm (f x) (D dt f x)).trans
    (mul_le_mul (le_max_left _ ‖p x‖) (le_max_left _ ‖D dt p x‖)
      (norm_nonneg _) ((norm_nonneg _).trans (le_max_left _ _)))
  have h₂ := (abs_real_inner_le_norm (p x) (D dt p x)).trans
    (mul_le_mul (le_max_right ‖f x‖ _) (le_max_right ‖D dt f x‖ _)
      (norm_nonneg _) ((norm_nonneg _).trans (le_max_left _ _)))
  linarith only [h₁,h₂]

theorem primal_density_derivative {q : Chart} {F : Point → Point} {x : Point}
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hΦ : ContDiffAt ℝ ∞ (q.Φ ∘ F) x) (α : Word) :
    |D dt (fun y => ‖(pulledStateJet q F α y).1‖^2 + (pulledPositionJet q F α y)^2) x| ≤
      4 * ‖jet α (nativeValue q ∘ F) x‖ * ‖step none (jet α (nativeValue q ∘ F)) x‖ := by
  have hP : ContDiffAt ℝ ∞ (nativeValue q ∘ F) x := hz.fst.prodMk hΦ
  let f := fun y => (pulledStateJet q F α y).1
  let p := pulledPositionJet q F α
  have hU := (HasD.eval ((jet_smooth hz α).differentiableAt (by simp)) dt).linear
    (ContinuousLinearMap.fst ℝ State _)
  have hU' : D dt f x = (pulledStateJet q F (none::α) x).1 := by
    rw [show D dt f x = (step none (jet α (state q ∘ F)) x).1 from hU.value,
      ← commute hz α none]
    rfl
  have hp' : D dt p x = pulledPositionJet q F (none::α) x := (commute hΦ α none).symm
  have he : step none (jet α (nativeValue q ∘ F)) x = (D dt f x, D dt p x) := by
    rw [← commute hP α none,← jet_cons,primal_jet_pair hz hΦ,hU',hp']
  rw [he,primal_jet_pair hz hΦ]
  exact primal_sq_pair (f:=f) (p:=p) hU.diff ((jet_smooth hΦ α).differentiableAt (by simp))

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
