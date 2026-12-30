import MHDFourCusp.TiltedPhysicalDefectBound
import MHDFourCusp.TiltedCellSignedMass

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set
open PressureRows (Chart D Axis dy db)
open Divergence (dt)
open Recovery.Product
open PressureEnergy (Col)
open scoped ContDiff

/-- The Piola defect costs only a word-independent coefficient times
the exact tilted density. In particular a compact physical coefficient,
small first jets and a positive slope margin cost (O(ε)/m), not
a term proportional to the number of time letters. -/
theorem entrance_word_piola_current_bound
    (K : Set State) (hk : IsCompact K) (hΩ : K ⊆ Ω) :
    ∃ L ≥ (0 : ℝ), ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (M m : ℝ),
      let p := affineClock t d₀ g x
      let H := entranceWordColumn q t d₀ g α
      let Z := (base q).Z H p
      let B := Corrected.B (c q p) (H p)
      let b := (base q).curve H p
      let S := (base q).S p
      let a := fun i : Axis => t x * D (dy i) g x
      let q₀ := 1-(7/4 : ℝ)*∑ i, |a i|
      let vjet := q.J p * (‖D dt q.U p‖ + ∑ i : Axis, ‖D (dy i) q.U p‖) +
        (1 + |D dt q.Φ p| + ∑ i : Axis, |q.K i p|) * ‖D db q.U p‖
      PressureWord.Smooth q p → q.U p ∈ K →
      (∀ i : Axis, |q.U p (v i.succ)| + ConeSpeed.speed (q.U p) ≤ 7/4) →
      (∀ w, ‖w‖^2 ≤ M * A q p w w) →
      0 ≤ g x → 0 ≤ M → 0 < m → m ≤ q.J p → 0 < q₀ →
      |g x * (ColumnFlux.defect b S Z + ∑ i, ColumnFlux.defect b S (B i))| ≤
        (g x * L * vjet * M / q₀) / m * affineColumnCurrent q H t d₀ g .t x := by
  obtain ⟨L,hL,hbound⟩ := physical_defect_compact_raw K hk hΩ
  refine ⟨L,hL,?_⟩
  intro q t d₀ g x α M m p H Z B b S a q₀ vjet h hu hs hnorm hg hM hm hmJ hq₀
  have hv : 0 ≤ vjet := by
    dsimp only [vjet]
    have hp := h.valid.positive
    positivity
  have htest (w : State) : |physicalCoefficientDivergence q p w| ≤
      (L*vjet*M/q₀) * clockMass q p a w := by
    have hml := clockMass_lower q p h.valid a w hs
    rw [metricLength, Real.sq_sqrt (ConeSpeed.metric_nonneg h.valid.ambient w)] at hml
    have hma : A q p w w ≤ clockMass q p a w / q₀ := (le_div_iff₀ hq₀).mpr
      (by simpa only [A, mul_comm] using hml)
    calc
      _ ≤ L*vjet*‖w‖^2 := hbound q p w h hu
      _ ≤ L*vjet*(M*(clockMass q p a w / q₀)) := mul_le_mul_of_nonneg_left
        ((hnorm w).trans (mul_le_mul_of_nonneg_left hma hM)) (mul_nonneg hL hv)
      _ = _ := by ring
  have hmass (w : State) : 0 ≤ clockMass q p a w :=
    (mul_nonneg hq₀.le (sq_nonneg _)).trans (clockMass_lower q p h.valid a w hs)
  rw [entrance_word_defect_piola q t d₀ g x α h, abs_mul, abs_of_nonneg hg,
    affineColumnCurrent_time_signed]
  let W := clockMass q p a Z + ∑ i, clockMass q p a (B i)
  have hW : 0 ≤ W := add_nonneg (hmass Z) (Finset.sum_nonneg fun i _ => hmass (B i))
  change g x * |physicalCoefficientDivergence q p Z + ∑ i, physicalCoefficientDivergence q p (B i)| ≤
    (g x * L * vjet * M / q₀) / m * (q.J p * W)
  calc
    _ ≤ g x * ((L*vjet*M/q₀)*W) := by
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (htest Z)
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => htest (B i))))) hg
        |>.trans_eq ?_
      simp only [W, mul_add, Finset.mul_sum]
    _ = ((g x * L * vjet * M / q₀) / m) * (m * W) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmJ hW)
      (by positivity)

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_word_piola_current_bound
