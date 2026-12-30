import MHDFourCusp.TiltedRestart27Limit

/-!
# Compactness of all angular derivatives below the last order

The same filter works at all angles and for all derivatives. A bound
at order n+1 gives a Lipschitz bound at order n. A Taylor remainder
at each preceding order identifies the classical derivatives of the
limit. Consequently all the original pointwise budgets through n
hold without increasing their constants.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Set Filter Topology
open scoped ContDiff
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
theorem jet_lipschitz {f : X → E} {C : ℝ} (h : ContDiff ℝ 1 f)
    (b : ∀ z, ‖iteratedFDeriv ℝ 1 f z‖ ≤ C) (x y : X) :
    ‖f y - f x‖ ≤ C * ‖y-x‖ := by
  apply (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun z _ => h.differentiable le_rfl z) _ (mem_univ x) (mem_univ y)
  intro z _
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),norm_iteratedFDeriv_fderiv]
  exact b z

theorem iterated_limit (n : ℕ) (f : ℕ → X → E) {C : ℝ}
    (h : ∀ i, ContDiff ℝ (↑(n+1) : WithTop ℕ∞) (f i))
    (b : ∀ i z j, j ≤ n+1 → ‖iteratedFDeriv ℝ j (f i) z‖ ≤ C) :
    ContDiff ℝ (↑n : WithTop ℕ∞) (value f) ∧
    ∀ z j, j ≤ n → Tendsto (fun i => ‖iteratedFDeriv ℝ j (f i) z‖)
      along (𝓝 ‖iteratedFDeriv ℝ j (value f) z‖) ∧ ‖iteratedFDeriv ℝ j (value f) z‖ ≤ C := by
  induction n generalizing E with
  | zero =>
    have ht (x) := bounded f x (C := C) (Eventually.of_forall fun i => by
      simpa only [norm_iteratedFDeriv_zero] using b i x 0 (by decide))
    have hl (i) (x y : X) := jet_lipschitz (f := f i) (C := C) (by simpa using h i)
      (fun z => b i z 1 le_rfl) x y
    constructor
    · rw [Nat.cast_zero,← contDiffOn_univ,contDiffOn_zero]
      exact (lipschitz f (s := univ) (C := C) (fun x _ => ht x)
        (Eventually.of_forall fun i x _ y _ => hl i x y)).1
    intro z j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [norm_iteratedFDeriv_zero]
    exact ⟨(ht z).norm,le_of_tendsto (ht z).norm (Eventually.of_forall fun i => by
      simpa only [norm_iteratedFDeriv_zero] using b i z 0 (by decide))⟩
  | succ n ih =>
    let D := fun i => fderiv ℝ (f i)
    have diff (i) : ContDiff ℝ (↑(n+1) : WithTop ℕ∞) (D i) :=
      (h i).fderiv_right (by simp [Nat.cast_add])
    have fee (i z j) (hj : j ≤ n+1) : ‖iteratedFDeriv ℝ j (D i) z‖ ≤ C := by
      rw [show D i = fderiv ℝ (f i) from rfl,norm_iteratedFDeriv_fderiv]
      exact b i z (j+1) (by omega)
    have bound (i z) : ‖f i z‖ ≤ C ∧ ‖D i z‖ ≤ C :=
      ⟨by simpa only [norm_iteratedFDeriv_zero] using b i z 0 (by omega),
       by simpa only [norm_iteratedFDeriv_zero] using fee i z 0 (by omega)⟩
    have hc := (norm_nonneg _).trans (bound 0 0).1
    have der (i x) : HasFDerivAt (f i) (D i x) x :=
      ((h i).differentiable (by simp) x).hasFDerivAt
    have lip (i) (x y) := jet_lipschitz (f := D i) (C := C)
      ((diff i).of_le (by simp)) (fun z => fee i z 1 (by omega)) x y
    obtain ⟨_,limit⟩ := first f D hc convex_univ
      (Eventually.of_forall fun i x _ => (der i x).hasFDerivWithinAt)
      (Eventually.of_forall fun i x _ => bound i x)
      (Eventually.of_forall fun i x _ y _ => lip i x y)
    have exactD (x) : HasFDerivAt (value f) (value D x) x :=
      (limit x (mem_univ _)).1.hasFDerivAt univ_mem
    have eq : fderiv ℝ (value f) = value D := funext fun x => (exactD x).fderiv
    obtain ⟨hd,paid⟩ := ih D diff fee
    constructor
    · rw [Nat.cast_succ,contDiff_succ_iff_fderiv,eq]
      exact ⟨fun x => (exactD x).differentiableAt,by simp,hd⟩
    intro z j hj
    cases j with
    | zero =>
      simp only [norm_iteratedFDeriv_zero]
      have lim := (limit z (mem_univ _)).2.1.norm
      exact ⟨lim,le_of_tendsto lim (Eventually.of_forall fun i => (bound i z).1)⟩
    | succ j =>
      simp only [← norm_iteratedFDeriv_fderiv,eq]
      exact paid z j (by omega)

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.iterated_limit
