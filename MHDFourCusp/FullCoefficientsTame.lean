import MHDFourCusp.FullCoefficientsInterpolation
import MHDFourCusp.PressureErrorLinear
import MHDFourCusp.PressureCommutator

/-! Transfer the exact fixed-sample identities to the weighted state jets.
No compactness of a set of eigenvector normalizations near zero is used. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Eigen)
open CoreProjection
open scoped ContDiff Topology

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem interpolates_fderiv (f : ℝ → E → F)
    (h : ∀ z, Interpolates (fun a => f a z)) {z : E}
    (hh₁ : DifferentiableAt ℝ (f 1) z) (hh₂ : DifferentiableAt ℝ (f 2) z)
    (hh₃ : DifferentiableAt ℝ (f 3) z) :
    Interpolates (fun a => fderiv ℝ (f a) z) := by
  intro a ha
  have eq : (fun w => a • f a w) =
      (fun w => c₁ a • f 1 w + c₂ a • f 2 w + c₃ a • f 3 w) :=
    funext fun w => h w a ha
  have hdiff : DifferentiableAt ℝ (fun w => a • f a w) z := eq.symm ▸
    ((hh₁.const_smul _).add (hh₂.const_smul _)).add (hh₃.const_smul _)
  have d : DifferentiableAt ℝ (f a) z := by
    have hh := hdiff.const_smul a⁻¹
    simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using hh
  have hh := congrArg (fun g : E → F => fderiv ℝ g z) eq
  dsimp only at hh
  rw [fderiv_const_smul d] at hh
  rw [fderiv_add ((hh₁.const_smul _).add (hh₂.const_smul _)) (hh₃.const_smul _),
      fderiv_add (hh₁.const_smul _) (hh₂.const_smul _),
      fderiv_const_smul hh₁, fderiv_const_smul hh₂, fderiv_const_smul hh₃] at hh
  exact hh

theorem interpolates_fderiv_near (f : ℝ → E → F)
    (h : ∀ z, Interpolates (fun a => f a z)) {z : E}
    (h₁ : ContDiffAt ℝ ∞ (f 1) z) (h₂ : ContDiffAt ℝ ∞ (f 2) z)
    (h₃ : ContDiffAt ℝ ∞ (f 3) z) :
    ∀ᶠ y in 𝓝 z, Interpolates (fun a => fderiv ℝ (f a) y) := by
  have ev {g : E → F} (hg : ContDiffAt ℝ ∞ g z) :
      ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y :=
    ((hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ hy => hy.differentiableAt le_rfl
  filter_upwards [ev h₁,ev h₂,ev h₃] with y hy₁ hy₂ hy₃
  exact interpolates_fderiv f h hy₁ hy₂ hy₃

private theorem interpolation_sizes {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    |c₁ a| ≤ 6 ∧ |c₂ a| ≤ 6 ∧ |c₃ a| ≤ 6 := by
  have h1 : |a-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have h2 : |a-2| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  have h3 : |a-3| ≤ 3 := abs_le.mpr (by constructor <;> linarith)
  unfold c₁ c₂ c₃
  simp only [abs_mul,abs_div,abs_neg,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)]
  have b13 := mul_le_mul h1 h3 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have b12 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have b23 := mul_le_mul h2 h3 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem weighted_of_samples {a w B₁ B₂ B₃ : ℝ} {v v₁ v₂ v₃ : F}
    (ha : 0 < a) (hu : a ≤ 1) (hw : 0 ≤ w)
    (hi : a • v = c₁ a • v₁ + c₂ a • v₂ + c₃ a • v₃)
    (h₁ : w * ‖v₁‖ ≤ B₁) (h₂ : w * ‖v₂‖ ≤ B₂) (h₃ : w * ‖v₃‖ ≤ B₃) :
    w * ‖v‖ ≤ (6*(B₁+B₂+B₃))/a := by
  obtain ⟨c1,c2,c3⟩ := interpolation_sizes ha hu
  have tri : ‖a • v‖ ≤ ‖c₁ a • v₁‖ + ‖c₂ a • v₂‖ + ‖c₃ a • v₃‖ := by
    rw [hi]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have hh := mul_le_mul_of_nonneg_left tri hw
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hh
  apply (le_div_iff₀ ha).mpr
  calc
    w * ‖v‖ * a ≤ abs (c₁ a) * (w*‖v₁‖) + abs (c₂ a) * (w*‖v₂‖) + abs (c₃ a) * (w*‖v₃‖) := by
      convert hh using 1 <;> ring
    _ ≤ 6*(w*‖v₁‖) + 6*(w*‖v₂‖) + 6*(w*‖v₃‖) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right c1 (mul_nonneg hw (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right c2 (mul_nonneg hw (norm_nonneg _))))
        (mul_le_mul_of_nonneg_right c3 (mul_nonneg hw (norm_nonneg _)))
    _ ≤ 6*(B₁+B₂+B₃) := by linarith

theorem parametric_composition_local (f : ℝ → E → F) (N : ℕ) {K : Set E} {U : ℝ}
    (hK : IsCompact K) (hU : 0 ≤ U) (hi : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, Interpolates (fun a => f a y))
    (hs : ∀ a, a ≠ 0 → ∀ z ∈ K, ContDiffAt ℝ ∞ (f a) z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → @Composition E F _ _ _ _ N N K U (C/a) (f a) := by
  obtain ⟨P,hP,p⟩ := composition N N hK hU (hs 1 (by norm_num))
  obtain ⟨Q,hQ,q⟩ := composition N N hK hU (hs 2 (by norm_num))
  obtain ⟨R,hR,r⟩ := composition N N hK hU (hs 3 (by norm_num))
  refine ⟨6*(P+Q+R),by positivity,?_⟩
  intro a ha hu m T Y x hm hm' hT hY hYK hYt α hα hα'
  let A : Point → F := f 1 ∘ Y
  let B : Point → F := f 2 ∘ Y
  let D : Point → F := f 3 ∘ Y
  have hA : ContDiffAt ℝ ∞ A x := (hs 1 (by norm_num) _ hYK).comp x hY
  have hB : ContDiffAt ℝ ∞ B x := (hs 2 (by norm_num) _ hYK).comp x hY
  have hD : ContDiffAt ℝ ∞ D x := (hs 3 (by norm_num) _ hYK).comp x hY
  have hscaled : (fun y => a • (f a ∘ Y) y) =ᶠ[𝓝 x]
      (fun y => (c₁ a • A y + c₂ a • B y) + c₃ a • D y) :=
    (hY.continuousAt.tendsto.eventually (hi _ hYK)).mono fun y hy => hy a ha.ne'
  have hjet := (jet_congr hscaled α).eq_of_nhds
  rw [jet_const_scalar ((hs a ha.ne' _ hYK).comp x hY),
    jet_add ((hA.const_smul _).add (hB.const_smul _)) (hD.const_smul _),
    jet_add (hA.const_smul _) (hB.const_smul _),
    jet_const_scalar hA, jet_const_scalar hB, jet_const_scalar hD] at hjet
  have hp := p hm hm' hT hY hYK hYt α hα hα'
  have hq := q hm hm' hT hY hYK hYt α hα hα'
  have hr := r hm hm' hT hY hYK hYt α hα hα'
  constructor
  · intro h
    exact weighted_of_samples ha hu (Real.rpow_nonneg hm.le _) hjet
      (hp.sup h) (hq.sup h) (hr.sup h)
  · intro h
    have hb := weighted_of_samples ha hu (Real.rpow_nonneg hm.le _) hjet
      (hp.high h) (hq.high h) (hr.high h)
    refine hb.trans_eq ?_
    ring

theorem uniform_scaled_full (N : ℕ) {e : Eigen} {K : Set Q} {U : ℝ}
    (hK : IsCompact K) (hU : 1 ≤ U)
    (hreg : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → Uniform (e.scaled a) K N U (C/a) := by
  have u : 0 ≤ U := zero_le_one.trans hU
  have op (a : ℝ) (z : Q) (hz : z ∈ K) := op_smooth (regular_fixed (hreg z hz) a)
  have fo (a : ℝ) (z : Q) (hz : z ∈ K) := forcing_smooth (regular_fixed (hreg z hz) a)
  have un (a : ℝ) (z : Q) (hz : z ∈ K) := unitOp_smooth (regular_fixed (hreg z hz) a)
  have hiUnit (z : Q) : Interpolates (fun a => unitOp (e.scaled a) z) :=
    operator_interpolates e (StripNorm.Frozen.unitSpacing z)
  obtain ⟨A,hA,a⟩ := parametric_composition_local _ N hK u (fun z _ => Filter.Eventually.of_forall (operator_interpolates e))
    (fun b _ => op b)
  obtain ⟨B,hB,b⟩ := parametric_composition_local _ N hK u (fun z _ => Filter.Eventually.of_forall (forcing_interpolates e))
    (fun b _ => fo b)
  obtain ⟨D,hD,d⟩ := parametric_composition_local _ N hK u (fun z _ => Filter.Eventually.of_forall hiUnit) (fun b _ => un b)
  obtain ⟨G,hG,g⟩ := parametric_composition_local _ N hK u
    (fun z hz => interpolates_fderiv_near _ (operator_interpolates e)
      (op 1 z hz) (op 2 z hz) (op 3 z hz))
    (fun a _ z hz => (op a z hz).fderiv_right (m := ∞) (by simp))
  obtain ⟨H,hH,h⟩ := parametric_composition_local _ N hK u
    (fun z hz => interpolates_fderiv_near _ (forcing_interpolates e)
      (fo 1 z hz) (fo 2 z hz) (fo 3 z hz))
    (fun a _ z hz => (fo a z hz).fderiv_right (m := ∞) (by simp))
  refine ⟨A+B+D+G+H,by positivity,?_⟩
  intro ε he hu q x m hEq hK' data
  have hP (p : ℝ) (hp : p ≤ A+B+D+G+H) : p/ε ≤ (A+B+D+G+H)/ε :=
    div_le_div_of_nonneg_right hp he.le
  refine ⟨div_nonneg (by positivity) he.le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq]; exact Composition.at_point (a ε he hu) hK' data (hP A (by linarith))
  · rw [hEq]; exact Composition.at_point (b ε he hu) hK' data (hP B (by linarith))
  · rw [hEq]; exact Composition.at_point (g ε he hu) hK' data (hP G (by linarith))
  · rw [hEq]; exact Composition.at_point (h ε he hu) hK' data (hP H (by linarith))
  · rw [hEq]; exact Composition.at_point (d ε he hu) hK' data (hP D (by linarith))

set_option maxHeartbeats 1600000 in
/-- All rows of the original MHD commutator, evaluated at the actual
state. The samples only change the eigenvector normalization. -/
theorem commutator_interpolates {e : Eigen} {q : PressureRows.Chart} {x : Point}
    (hq : Smooth q x) (hr : (symbols e).RegularAt (state q x)) (α : Word) :
    Interpolates (fun a => error α (operator (e.scaled a))
      (forcing (e.scaled a)) (state q) x) := by
  intro a ha
  let A (b : ℝ) := operator (e.scaled b)
  let f (b : ℝ) := forcing (e.scaled b)
  have osa (b) : ContDiffAt ℝ ∞ (A b ∘ state q) x :=
    (op_smooth (regular_fixed hr b)).comp x hq.packed
  have fsa (b) : ContDiffAt ℝ ∞ (f b ∘ state q) x :=
    (forcing_smooth (regular_fixed hr b)).comp x hq.packed
  change a • error α (A a) (f a) (state q) x =
    c₁ a • error α (A 1) (f 1) (state q) x +
    c₂ a • error α (A 2) (f 2) (state q) x +
    c₃ a • error α (A 3) (f 3) (state q) x
  have hA : (fun z => a • A a z) =
      (fun z => c₁ a • A 1 z + c₂ a • A 2 z + c₃ a • A 3 z) :=
    funext fun z => operator_interpolates e z a ha
  have hf : (fun z => a • f a z) =
      (fun z => c₁ a • f 1 z + c₂ a • f 2 z + c₃ a • f 3 z) :=
    funext fun z => forcing_interpolates e z a ha
  rw [← error_smul_operator (osa a) (fsa a),hA,hf]
  have ascale (b r : ℝ) : ContDiffAt ℝ ∞ ((fun z => r • A b z) ∘ state q) x :=
    (osa b).const_smul r
  have fscale (b r : ℝ) : ContDiffAt ℝ ∞ ((fun z => r • f b z) ∘ state q) x :=
    (fsa b).const_smul r
  have asum : ContDiffAt ℝ ∞ ((fun z => c₁ a • A 1 z + c₂ a • A 2 z) ∘ state q) x :=
    (ascale 1 _).add (ascale 2 _)
  have fsum : ContDiffAt ℝ ∞ ((fun z => c₁ a • f 1 z + c₂ a • f 2 z) ∘ state q) x :=
    (fscale 1 _).add (fscale 2 _)
  rw [error_add_operator asum (ascale 3 (c₃ a)) fsum (fscale 3 (c₃ a))]
  rw [error_add_operator (ascale 1 (c₁ a)) (ascale 2 (c₂ a))
    (fscale 1 (c₁ a)) (fscale 2 (c₂ a))]
  rw [error_smul_operator (osa 1) (fsa 1), error_smul_operator (osa 2) (fsa 2),
    error_smul_operator (osa 3) (fsa 3)]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.uniform_scaled_full

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.commutator_interpolates
