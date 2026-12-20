import EntryShift
import EntryControl

/-!
# Transferring the comparison to the two graph positions

First control the displacement by the error in the undifferentiated
state. For higher derivatives we move only the reference value. This
uses one further derivative of the smooth reference along the fiber.
-/
namespace Cusp.Entry
open FromGraph Chain Set
open scoped ContDiff

variable {I κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : I → ℝ} {K p : ℕ} {e : κ → D} {a : κ} {l : D →L[ℝ] ℝ}
  {φ ψ : I → D → ℝ} {x : I → D} {u v : I → D → E} {L : ℝ}

theorem entry_compare {Φ Ψ : D → ℝ} {z : D} {f g : D → E}
    (hg : ContDiff ℝ ∞ g)
    (bound : ∀ s ∈ Icc (0:ℝ) 1, ‖mixed e [a] g (fiberPoint e a l Φ Ψ z s)‖ ≤ L) :
    ‖f (graphMap e a l Φ z) - g (graphMap e a l Ψ z)‖ ≤
      ‖f (graphMap e a l Φ z) - g (graphMap e a l Φ z)‖ + L * |Φ z - Ψ z| := by
  rw [← dist_eq_norm,← dist_eq_norm]
  refine (dist_triangle _ (g (graphMap e a l Φ z)) _).trans (add_le_add le_rfl ?_)
  rw [dist_eq_norm]
  exact entry_transport hg bound

theorem position_control {U₀ : E} {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hc : 0 < c)
    (label : ∀ i, ℓ (u i (graphMap e a l (φ i) (x i)) - U₀) =
      ℓ (v i (graphMap e a l (ψ i) (x i)) - U₀))
    (slope : ∀ i s, s ∈ Icc (0:ℝ) 1 →
      c ≤ ℓ (mixed e [a] (v i) (fiberPoint e a l (φ i) (ψ i) (x i) s)))
    (hu : Control δ K 0 (fun i => u i (graphMap e a l (φ i) (x i)))
      (fun i => v i (graphMap e a l (φ i) (x i))))
    (hb : ∀ i, |ψ i (x i)| ≤ L) (ha : ∀ i, |φ i (x i)| ≤ L) :
    Control δ K 0 (fun i => φ i (x i)) (fun i => ψ i (x i)) := by
  obtain ⟨C,hC,h⟩ := hu
  have hp : 0 ≤ ‖ℓ‖/c := div_nonneg (norm_nonneg _) hc.le
  refine ⟨max L (‖ℓ‖/c*C),(mul_nonneg hp hC).trans (le_max_right _ _),?_⟩
  intro i
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  refine ⟨(hb i).trans (le_max_left _ _),fun _ => (ha i).trans (le_max_left _ _),?_⟩
  refine (entry_shift (hv i) hc (label i) (slope i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h i).2.2 hp).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

theorem shifted_control
    (hφ : Control δ K 0 (fun i => φ i (x i)) (fun i => ψ i (x i)))
    (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hl : ∀ i s, s ∈ Icc (0:ℝ) 1 →
      ‖mixed e [a] (v i) (fiberPoint e a l (φ i) (ψ i) (x i) s)‖ ≤ L)
    (hu : Control δ K p (fun i => u i (graphMap e a l (φ i) (x i)))
      (fun i => v i (graphMap e a l (φ i) (x i))))
    (hb : ∀ i, ‖v i (graphMap e a l (ψ i) (x i))‖ ≤ L) :
    Control δ K p (fun i => u i (graphMap e a l (φ i) (x i)))
      (fun i => v i (graphMap e a l (ψ i) (x i))) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨B,hB,k⟩ := hφ
  let M := max L (C + |L| * B)
  have hCM : C ≤ M :=
    (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hB)).trans (le_max_right _ _)
  refine ⟨M,hC.trans hCM,?_⟩
  intro i
  refine ⟨(hb i).trans (le_max_left _ _),fun hp => ((h i).2.1 hp).trans hCM,?_⟩
  have hd := (k i).2.2
  rw [Real.norm_eq_abs] at hd
  refine (entry_compare (hv i) (hl i)).trans ?_
  refine (add_le_add (h i).2.2
    (mul_le_mul (le_abs_self L) hd (abs_nonneg _) (abs_nonneg _))).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end Cusp.Entry
