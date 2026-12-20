import SpatialWords

/-!
# Derivatives along segments in the spatial cell

The difference of the two endpoints is a linear combination of the
coordinate directions. Expanding one derivative at a time controls
all derivatives along the segment by spatial words alone.
-/
namespace Cusp.Cell
open Strip Chain Set
open scoped ContDiff
noncomputable section

variable {n : ℕ} {a b : Point n} {D F κ : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Iteration in the direction with coordinate vector h. -/
def rayColumn (e : κ → D) (p : Fin (n+1) → κ) (h : Point n) :
    ℕ → (D → F) → D → F
  | 0, f, z => f z
  | j+1, f, z => ∑ i, h i • rayColumn e p h j (directional e (p i) f) z

theorem ray_column_deriv (L : Point n →L[ℝ] D) (e : κ → D) (p : Fin (n+1) → κ)
    (hL : ∀ i, L (Pi.single i 1) = e (p i)) (v : D) (x y : Point n)
    {f : D → F} (hf : ContDiff ℝ ∞ f) (j : ℕ) (u : ℝ) :
    HasDerivAt (fun s : ℝ => rayColumn e p (y-x) j f (v + L ((1-s) • x + s • y)))
      (rayColumn e p (y-x) (j+1) f (v + L ((1-u) • x + u • y))) u := by
  induction j generalizing f with
  | zero =>
    have hs (h : Point n) : (∑ i, h i • (Pi.single i 1 : Point n)) = h := by
      simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single h
    have hdir : L (y-x) = ∑ i, (y-x) i • e (p i) := by
      calc
        _ = L (∑ i, (y-x) i • (Pi.single i 1 : Point n)) := congrArg L (hs _).symm
        _ = _ := by simp only [map_sum, map_smul, hL]
    have hc : HasDerivAt (fun s : ℝ => (1-s) • x + s • y) (y-x) u := by
      exact ((((hasDerivAt_id' u).const_sub 1).smul_const x).add
        ((hasDerivAt_id' u).smul_const y)).congr_deriv (by
          rw [neg_smul, one_smul, one_smul, add_comm, ← sub_eq_add_neg])
    have hv := (L.hasFDerivAt.comp_hasDerivAt u hc).const_add v
    have hd := ((contDiff_infty_iff_fderiv.mp hf).1 _).hasFDerivAt.comp_hasDerivAt u hv
    rw [hdir, map_sum] at hd
    simpa only [Function.comp_apply, map_smul, rayColumn, directional] using hd
  | succ j ih =>
    simpa only [rayColumn] using HasDerivAt.sum (u := Finset.univ)
      (A := fun i s => (y-x) i • rayColumn e p (y-x) j (directional e (p i) f)
        (v + L ((1-s) • x + s • y)))
      (A' := fun i => (y-x) i • rayColumn e p (y-x) (j+1) (directional e (p i) f)
        (v + L ((1-u) • x + u • y)))
      (fun i _ => (ih (f := directional e (p i) f) (Composition.smooth e [p i] hf)).const_smul ((y-x) i))

theorem ray_column_bound (e : κ → D) (t : κ) (p : Fin (n+1) → κ)
    (hspace : ∀ i, p i ≠ t) (h : Point n) {B M : ℝ} (hB : 1 ≤ B)
    (hM : 0 ≤ M) (hs : ∑ i, |h i| ≤ B)
    (f : D → F) (z : D) (j : ℕ)
    (hm : ∀ α : List κ, α.length ≤ j → t ∉ α → ‖mixed e α f z‖ ≤ M) :
    ‖rayColumn e p h j f z‖ ≤ B^j * M := by
  induction j generalizing f with
  | zero =>
    rw [pow_zero, one_mul, rayColumn]
    exact hm [] (by simp) (by simp)
  | succ j ih =>
    rw [rayColumn, pow_succ', mul_assoc]
    refine (norm_sum_le _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hs (mul_nonneg
      (pow_nonneg (zero_le_one.trans hB) _) hM))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (ih _ ?_) (abs_nonneg _)
    intro α hα ht
    rw [← mixed_cons]
    exact hm _ (Nat.succ_le_succ hα) (by simp [Ne.symm (hspace i), ht])

variable [Fintype κ] [DecidableEq κ]

theorem ray_jet (L : Point n →L[ℝ] D) (e : κ → D) (t : κ) (p : Fin (n+1) → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : D) (f : D → F), ContDiff ℝ ∞ f → ∀ (x y : Icc a b),
      ∃ g : ℕ → ℝ → F, g 0 0 = f (v + L x.val) ∧ (∀ j u, HasDerivAt (g j) (g (j+1) u) u) ∧
        ∀ j ≤ k, ∀ u : ℝ, ‖g j u‖ ≤ C * ∑ α ∈ spatialWords t k,
          ‖mixed e α f (v + L ((1-u) • x.val + u • y.val))‖ := by
  let B := max 1 (∑ i, (b i - a i))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B^k,pow_nonneg (zero_le_one.trans hB) _,?_⟩
  intro v f hf x y
  let Z := fun u : ℝ => v + L ((1-u) • x.val + u • y.val)
  refine ⟨fun j u => rayColumn e p (y.val-x.val) j f (Z u),?_,
    ray_column_deriv L e p hL v _ _ hf,?_⟩
  · simp [rayColumn,Z]
  intro j hj u
  have hs : ∑ i, |(y.val-x.val) i| ≤ B := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_max_right _ _)
    exact abs_sub_le_iff.mpr ⟨sub_le_sub (y.property.2 i) (x.property.1 i),
      sub_le_sub (x.property.2 i) (y.property.1 i)⟩
  have hM : 0 ≤ ∑ α ∈ spatialWords t k, ‖mixed e α f (Z u)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine le_trans (ray_column_bound e t p hspace _ hB hM hs f (Z u) j ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hj) hM)
  intro α hα ht
  exact Finset.single_le_sum (f := fun β => ‖mixed e β f (Z u)‖)
    (fun _ _ => norm_nonneg _) (mem_spatialWords.mpr ⟨hα.trans hj,ht⟩)

end
end Cusp.Cell
