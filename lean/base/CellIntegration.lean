import Cell
import PeriodicData

/-!
# A rectangular period cell with the induced volume measure

To integrate one derivative, put a scalar test into a single coordinate
of a vector field. Its divergence is that derivative. The divergence
theorem on the cell then uses either the vanishing cutoff on the two
label faces or the matching values on the two transverse faces.
-/

namespace Cusp.StripNorm
open MeasureTheory Strip Set Chain Frame
open scoped ContDiff
noncomputable section

variable {n : ℕ} {l u : Point n} {j k : Fin (n+1)}

def cellPair (l u : Point n) (k : Fin (n+1)) (z v : Icc l u) : Prop :=
  v.val = z.val + (u k - l k) • (Pi.single k 1 : Point n)

theorem cellPair_faces (h : l ≤ u) (k : Fin (n+1))
    (s : Fin n → ℝ) (hs : s ∈ Icc (l ∘ k.succAbove) (u ∘ k.succAbove)) :
    cellPair l u k
      ⟨k.insertNth (l k) s, Fin.insertNth_mem_Icc.mpr ⟨⟨le_rfl,h k⟩,hs⟩⟩
      ⟨k.insertNth (u k) s, Fin.insertNth_mem_Icc.mpr ⟨⟨h k,le_rfl⟩,hs⟩⟩ := by
  unfold cellPair
  funext i
  by_cases hi : i = k
  · subst i
    simp
  · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hi
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, add_zero]
    rw [← hr, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem cell_divergence (p : Point n →L[ℝ] ℝ) (k : Fin (n+1)) :
    divergence (p.smulRight (Pi.single k 1 : Point n)) = p (Pi.single k 1) := by
  unfold divergence
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [Pi.single_apply, hi, Ne.symm hi]
  · simp

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {χ χ' : ℝ → ℝ} {L : Point n →L[ℝ] D}

/-- For a transverse coordinate the last factor is zero, while for
the label coordinate it is one. -/
theorem cell_coordinate (h : l ≤ u) (hl : χ (l j) = 0) (hu : χ (u j) = 0)
    (hχ : ∀ x ∈ Icc (l j) (u j), HasDerivAt χ (χ' x) x)
    (hc : ContinuousOn χ' (Icc (l j) (u j)))
    (V : Point n → D) (hd : ∀ x ∈ Icc l u, HasFDerivAt V L x)
    (k : Fin (n+1)) (f : D → ℝ)
    (hf : ∀ z : Icc l u, ContDiffAt ℝ 1 f (V z))
    (hp : k ≠ j → ∀ z v, cellPair l u k z v → f (V z) = f (V v)) :
    (∫ z, χ (z.val j) ^ 2 * fderiv ℝ f (V z.val) (L (Pi.single k 1)) ∂Cell.cellVolume l u) =
      -(∫ z, 2 * χ (z.val j) * χ' (z.val j) *
        (f (V z.val) * (Pi.single k 1 : Point n) j) ∂Cell.cellVolume l u) := by
  let P := fun x => f (V x) • (Pi.single k 1 : Point n)
  let DP := fun x => ((fderiv ℝ f (V x)).comp L).smulRight (Pi.single k 1 : Point n)
  have hP (x : Point n) (hx : x ∈ Icc l u) : HasFDerivAt P (DP x) x :=
    ((((hf ⟨x,hx⟩).differentiableAt le_rfl).hasFDerivAt.comp x (hd x hx)).smul_const _)
  have hmatch : TransversePeriodic l u j P := by
    intro i hi s hs
    by_cases he : i = k
    · subst i
      have heq : f (V (k.insertNth (l k) s)) = f (V (k.insertNth (u k) s)) :=
        hp hi _ _ (cellPair_faces h k s hs)
      rw [show P (k.insertNth (u k) s) = P (k.insertNth (l k) s) by unfold P; rw [heq]]
    · simp [P, Pi.single_apply, he, Ne.symm he]
  let g := fun x => fderiv ℝ f (V x) (L (Pi.single k 1))
  have hg : ContinuousOn g (Icc l u) := by
    intro x hx
    have hdf : ContinuousAt (fun z => fderiv ℝ f z (L (Pi.single k 1))) (V x) :=
      (((hf ⟨x,hx⟩).fderiv_right (m := 0) (by simp)).clm_apply
        (contDiffAt_const (c := L (Pi.single k 1)))).continuousAt
    exact (hdf.comp (hd x hx).continuousAt).continuousWithinAt
  have hb (x : Point n) (_ : x ∈ Icc l u) : (0 : ℝ) + divergence (DP x) = g x := by
    rw [zero_add]
    exact cell_divergence _ k
  have hbdy := integrated_balance (rate := fun _ => 0) h hl hu hχ hc hP hmatch
    continuousOn_const hg hb
  simp only [mul_zero, integral_zero] at hbdy
  rw [← integral_subtype_comap measurableSet_Icc (fun x => χ (x j) ^ 2 * g x),
    ← integral_subtype_comap measurableSet_Icc
      (fun x => 2 * χ (x j) * χ' (x j) * P x j)] at hbdy
  exact eq_neg_of_add_eq_zero_left hbdy.symm

variable {κ ι : Type*} {e : κ → D} {a : κ} {y : ι → κ}

theorem StripIntegration.of_cell (h : l ≤ u) (hl : χ (l j) = 0) (hu : χ (u j) = 0)
    (hχ : ∀ x ∈ Icc (l j) (u j), HasDerivAt χ (χ' x) x)
    (hc : ContinuousOn χ' (Icc (l j) (u j)))
    (origin : ℝ → D) (k : ι → Fin (n+1)) (hk : ∀ i, k i ≠ j)
    (ha : L (Pi.single j 1) = e a) (hy : ∀ i, L (Pi.single (k i) 1) = e (y i))
    (t₀ t₁ : ℝ) :
    StripIntegration (Cell.cellVolume l u) e a y (fun τ z => origin τ + L z.val)
      (fun z => χ (z.val j)) (fun z => 2 * χ (z.val j) * χ' (z.val j)) t₀ t₁
      (fun i => cellPair l u (k i)) := by
  have hd (τ : ℝ) (x : Point n) (_ : x ∈ Icc l u) :
      HasFDerivAt (fun v => origin τ + L v) L x := L.hasFDerivAt.const_add _
  constructor
  · intro τ _ f hf
    have hb := cell_coordinate h hl hu hχ hc _ (hd τ) j f hf (fun hn => (hn rfl).elim)
    simpa only [ha, Pi.single_eq_same, mul_one, directional] using hb
  · intro τ _ i f hf hp
    have hb := cell_coordinate h hl hu hχ hc _ (hd τ) (k i) f hf (fun _ => hp)
    simpa only [hy, Pi.single_eq_of_ne (Ne.symm (hk i)), mul_zero, integral_zero, neg_zero,
      directional] using hb

variable {E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q r : D → Q ι E}

theorem Periodic.of_cell (origin : ℝ → D) (k : ι → Fin (n+1))
    (hq : ∀ i, Function.Periodic q ((u (k i) - l (k i)) • L (Pi.single (k i) 1)))
    (hr : ∀ i, Function.Periodic r ((u (k i) - l (k i)) • L (Pi.single (k i) 1)))
    (t₀ t₁ : ℝ) :
    Periodic (fun i => cellPair l u (k i)) e q r (fun τ z => origin τ + L z.val) t₀ t₁ := by
  refine Periodic.of_translations _ ?_ hq hr
  intro τ _ i z v hz
  unfold cellPair at hz
  rw [hz, map_add, map_smul, add_assoc]

end
end Cusp.StripNorm
