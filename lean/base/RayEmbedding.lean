import RayTaylor
import RayAverage
import RayJet
import RayMass

/-!
# The pointwise estimate at the spatial Sobolev order

We only differentiate in the directions given by the columns of L.
The estimate is uniform in the translation of the cell and in the
smooth function on the ambient space.
-/
namespace Cusp.Cell
open Strip Set MeasureTheory Chain Weights Exchange
open scoped ContDiff
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ}

/-- Bound all Taylor coefficients at the far endpoint by one majorant.
The factor 2 comes from differentiating the square of the ray parameter. -/
theorem ray_majorant (g : ℕ → ℝ → F) (hg : ∀ j u, HasDerivAt (g j) (g (j+1) u) u)
    (H : ℝ → ℝ) (hH : Continuous H) (control : ∀ j ≤ k+1, ∀ u, ‖g j u‖ ≤ H u) :
    ‖g 0 0‖ ≤ (((k:ℝ)+1)/2) * ((1:ℝ)^(2*k+1) * (2 * H (1^2))) +
      ∫ t in (0:ℝ)..1, t^(2*k+1) * (2 * H (t^2)) := by
  refine (ray_taylor (k := k) g hg).trans (add_le_add ?_ ?_)
  · refine (Finset.sum_le_sum (s := Finset.range (k+1)) (g := fun _ => H 1)
      (fun j hj => control j (Nat.le_of_lt (Finset.mem_range.mp hj)) 1)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      one_pow, one_pow]
    exact le_of_eq (by ring)
  · have h1 : Continuous (g (k+1)) := continuous_iff_continuousAt.mpr
      fun u => (hg _ u).continuousAt
    have ha : Continuous (fun t : ℝ => t^(2*k+1) * (2 * ‖g (k+1) (t^2)‖)) :=
      (continuous_id.pow _).mul (continuous_const.mul (h1.comp (continuous_id.pow 2)).norm)
    have hb : Continuous (fun t : ℝ => t^(2*k+1) * (2 * H (t^2))) :=
      (continuous_id.pow _).mul (continuous_const.mul (hH.comp (continuous_id.pow 2)))
    apply intervalIntegral.integral_mono_on zero_le_one (ha.intervalIntegrable _ _)
      (hb.intervalIntegrable _ _)
    intro t ht
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (control _ le_rfl (t^2)) zero_le_two) (pow_nonneg ht.1 _)

theorem ray_weight {Z : Type*} [TopologicalSpace Z] (H : ℝ → Z → ℝ)
    (hH : Continuous (Function.uncurry H)) (p : ℕ) :
    Continuous (Function.uncurry (fun (s : ℝ) (z : Z) => s^p * (2 * H (s^2) z))) := by
  have h : Continuous (fun u : ℝ × Z => (u.1^2,u.2)) :=
    (continuous_fst.pow 2).prodMk continuous_snd
  have h₁ : Continuous (fun u : ℝ × Z => u.1^p) := continuous_fst.pow p
  exact h₁.mul ((continuous_const (y := (2:ℝ))).mul (hH.comp h))

variable {n : ℕ} {a b : Point n} {D κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Fintype κ] [DecidableEq κ]

theorem ray_finish (ha : ∀ i, a i < b i) {k : ℕ} {W : ℝ} (v : F)
    (H : ℝ → Icc a b → ℝ) (hH : Continuous (Function.uncurry H))
    (bound : ∀ s ∈ Ioc (0:ℝ) 1, s^(2*k+1) * (∫ y, H (s^2) y ∂cellVolume a b) ≤ W)
    (jet : ∀ y, ∃ g : ℕ → ℝ → F, g 0 0 = v ∧ (∀ j u, HasDerivAt (g j) (g (j+1) u) u) ∧
      ∀ j ≤ k+1, ∀ u, ‖g j u‖ ≤ H u y) :
    ‖v‖ ≤ (((k:ℝ)+1)/2+1) * (2*W) / (cellVolume a b).real univ := by
  let U : ℝ → Icc a b → ℝ := fun s y => s^(2*k+1) * (2 * H (s^2) y)
  have hUc := ray_weight H hH (2*k+1)
  have hi (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : (∫ y, U s y ∂cellVolume a b) ≤ 2*W := by
    unfold U
    rw [integral_const_mul, integral_const_mul, mul_left_comm _ 2]
    exact mul_le_mul_of_nonneg_left (bound s hs) zero_le_two
  refine ray_average ha U hUc hi ?_ (by positivity)
  intro y
  obtain ⟨g,h0,hg,ctrl⟩ := jet y
  have hh : Continuous (fun s : ℝ => H s y) :=
    hH.comp (continuous_id.prodMk (continuous_const (y := y)))
  rw [← h0]
  exact ray_majorant (k := k) g hg (fun s => H s y) hh ctrl

/- The first integer strictly greater than half the dimension suffices.
The proof works at a corner as well as at an interior point. -/
set_option maxHeartbeats 1600000 in
theorem cell_embedding (ha : ∀ i, a i < b i) (L : Point n →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin (n+1) → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i))
    (d : ℕ) (hd : n+1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : D) (f : D → F), ContDiff ℝ ∞ f → ∀ x : Icc a b,
      ‖f (v + L x.val)‖ ≤ C * ∑ α ∈ spatialWords t (sob d),
        size (cellVolume a b) 1 (fun y : Icc a b => mixed e α f (v + L y.val)) := by
  let k := d/2
  have hk : n+1 ≤ 2*k+1 := by unfold k; omega
  obtain ⟨C,hC,jet⟩ := ray_jet (a := a) (b := b) (F := F) L e t p hspace hL (k+1)
  let m := cellVolume a b
  let M := size m 1 (fun _ => (1:ℝ))
  let P := ((k:ℝ)+1)/2
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hP : 0 ≤ P := by unfold P; positivity
  have hm : 0 < m.real univ := cell_mass_pos ha
  refine ⟨(P+1)*(2*(C*M))/m.real univ,div_nonneg (mul_nonneg (add_nonneg hP zero_le_one)
    (mul_nonneg zero_le_two (mul_nonneg hC hM))) hm.le,?_⟩
  intro v f hf x
  let B := spatialWords t (k+1)
  let u := fun (α : List κ) (z : Point n) => mixed e α f (v + L z)
  have hU (α : List κ) : Continuous (u α) :=
    (Composition.smooth e α hf).continuous.comp (continuous_const.add L.continuous)
  let Q := ∑ α ∈ B, size m 1 (fun y : Icc a b => u α y.val)
  let T := fun (s : ℝ) (y : Icc a b) => (1-s) • x.val + s • y.val
  let H := fun (s : ℝ) (y : Icc a b) => C * ∑ α ∈ B, ‖u α (T s y)‖
  have hT : Continuous (Function.uncurry T) :=
    ((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have hH : Continuous (Function.uncurry H) :=
    continuous_const.mul (continuous_finset_sum B (fun α _ => ((hU α).comp hT).norm))
  have bound (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      s^(2*k+1) * (∫ y, H (s^2) y ∂m) ≤ C * (M * Q) := by
    have he := ray_sum B x u hU hk hs
    unfold H
    rw [integral_const_mul, mul_left_comm _ C]
    exact mul_le_mul_of_nonneg_left he hC
  have est := ray_finish (k := k) ha (f (v + L x.val)) H hH bound (jet v f hf x)
  refine est.trans ?_
  change (P+1) * (2 * (C * (M * Q))) / m.real univ ≤ (P+1) * (2 * (C*M)) / m.real univ * Q
  exact le_of_eq (by rw [div_mul_eq_mul_div, mul_assoc, mul_assoc, mul_assoc])

end
end Cusp.Cell
