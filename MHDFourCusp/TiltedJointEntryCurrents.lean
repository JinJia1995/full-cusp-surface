import MHDFourCusp.TiltedJointEntryEnergy
import MHDFourCusp.TiltedLowerMaterialY
import MHDFourCusp.TiltedJointFlow
import MHDFourCusp.TiltedMinimumBudget
import MHDFourCusp.PressureValueBound

/-!
# The three entrance currents and the cost of a shrinking period cell

A zero value of the time functional kills the slope even on a non-flat
clock. The derivative words themselves are retained in that clock. The
minimum here is exactly the one in the energy. Its positivity follows
from compactness of the entrance slice, with no uniform floor.
-/
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set MeasureTheory Filter Topology
open PressureEnergy (Box Flux Col event)
open PressureRows (Chart Axis)
open Recovery.Product (power pulledStateJet pulledPositionJet)
open StripNorm (topWords)
open CartesianEnergy (bottom)
open MHDFourCusp.Terminal.ClockVariation (cutoff)
open scoped ContDiff

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ x : Point} {g : Point → ℝ}
  {cut : ℝ → ℝ} {ν ε M H B δ Δ : ℝ} {N : ℕ} {b : Box} {aux : Word → Flux}

/-- The affine material transport is exactly the old Y at the entrance.
In particular, no smallness comparison of the defect with J is needed. -/
theorem material_at_zero (G : PressureEnergy.Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (hx : t x = 0) :
    LowerMaterial.current G W t d₀ g .t x = G.current W .t (affineClock t d₀ g x) := by
  have hY (i : Axis) : LowerMaterial.U G W t d₀ g i x =
      G.Y W i (affineClock t d₀ g x) := by
    simp [LowerMaterial.U, LowerMaterial.tiltP, LowerMaterial.rate,
      LowerMaterial.rho, lowerClockSlope, hx]
  have hD : LowerMaterial.defect G W t d₀ g x = 0 := by
    simp only [LowerMaterial.defect, LowerMaterial.square, hY, Function.comp_apply]
    exact sub_self _
  simp only [LowerMaterial.current, PressureEnergy.correctedNormal, hD, mul_zero,
    add_zero, affineLowerCurrent, hx, zero_mul, Finset.sum_const_zero, sub_zero]

/-- The native representative is evaluated at the very same pulled word.
The identity does not even need a nonvanishing lapse away from this slice. -/
theorem actual_rows (q : Chart) (cut : ℝ → ℝ) (ν : ℝ)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (aux : Word → Flux) (ha : ∀ α, aux α .t = affineWordCompanion q t d₀ g α)
    (x : Point) (hx : t x = 0) (α : Word) :
    let W := entranceWordColumn q t d₀ g
    let G := PressureEnergy.Solution.graph q cut ν
    Rows q (affineClock t d₀ g) cut ν
      (fun a => LowerMaterial.current G (W a) t d₀ g)
      (fun a => affineColumnCurrent q (W a) t d₀ g)
      aux x α (W α) := by
  intro W G
  constructor
  · unfold W entranceWordColumn pulledStateJet
    simp only [affineClock, PressureRows.clockChange, hx, zero_mul, zero_smul,
      add_zero, add_sub_cancel_right]
  · exact material_at_zero G (W α) t d₀ g x hx
  · simp only [affineColumnCurrent, hx, zero_mul, Finset.sum_const_zero, sub_zero]
  · rw [ha]
    simp only [affineWordCompanion, affineGeometricCurrent, hx, zero_mul,
      Finset.sum_const_zero, sub_zero]
    rfl

private theorem cutoff_norm (hχ : b.χ = cutoff δ) (z : PressureEnergy.Space) :
    ‖b.weight z‖ ≤ 1 := by
  have ha : 0 ≤ cutoff δ (z 0) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hc : cutoff δ (z 0) ≤ 1 :=
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  rw [Box.weight,hχ,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ ha hc

private theorem part_le {I : Finset Word} {Y : Word → Flux} {m : ℝ → ℝ} {L s : ℝ}
    (hχ : b.χ = cutoff δ)
    (hY : ∀ α ∈ I, ∀ z : Cell b,
      ‖m s^(2*power α) * Y α .t (event s z)‖ ≤ L) :
    part b I Y m s ≤ I.card * (L * volume.real (Icc b.lo b.hi)) := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun α hα => ?_
  rw [← b.mass_const_mul]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top ?_
  intro z hz
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm hχ z)).trans
    (hY α hα ⟨z,hz⟩)

theorem cell_volume (hl : b.lo = bottom δ) (hu : b.hi = CartesianEnergy.top δ) :
    volume.real (Icc b.lo b.hi) = 2 * δ * (2*Real.pi)^2 := by
  have width (j : Fin 2) : b.hi j.succ - b.lo j.succ = 2*Real.pi := by
    rw [hu,hl,CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
  rw [measureReal_def,Real.volume_Icc_pi_toReal b.sides,Fin.prod_univ_three,
    show b.hi 1 - b.lo 1 = _ from width 0,
    show b.hi 2 - b.lo 2 = _ from width 1,
    hu,hl,CartesianEnergy.top_zero,CartesianEnergy.bottom_zero]
  ring

theorem minimum_on_entry {F : Point → Point} {s : ℝ}
    (u : ∀ z : Cell b, Input q F cut ν N ε M H B (event s z)) :
    let m := cutMinimum b (q.J ∘ F) s
    0 < m ∧ ∀ z : Cell b, m ≤ q.J (F (event s z)) := by
  letI : Nonempty (Cell b) := ⟨⟨b.lo,left_mem_Icc.mpr b.sides⟩⟩
  have hc : Continuous (cutLevel b (q.J ∘ F) s) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (u z).smooth.continuousAt.snd.fst.fst.comp
      (f := fun z : Cell b => event s z)
      (Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)).continuousAt
  have least : IsLeast (range (cutLevel b (q.J ∘ F) s)) (cutMinimum b (q.J ∘ F) s) :=
    (isCompact_range hc).isLeast_sInf (range_nonempty _)
  obtain ⟨z,hz⟩ := least.1
  exact ⟨(u z).valid.self_of_nhds.positive.trans_eq hz,
    fun y => least.2 (mem_range_self y)⟩

/-- The cost is fixed before the amplitude and independent of the clock,
the entrance time, the translation and the actual minimum spacing. -/
def initialCost (N : ℕ) (M H B Δ : ℝ) : ℝ :=
  (((Hierarchy.lower N).card : ℝ) + (topWords Index N).card + (Hierarchy.positive N).card) *
    wordPrice M H B * (2*Δ*(2*Real.pi)^2)

theorem parts_price (he : ε ∈ Ioc 0 1) (hN : 23 ≤ N)
    (hl : b.lo = bottom (Δ*ε^2)) (hu : b.hi = CartesianEnergy.top (Δ*ε^2))
    (hχ : b.χ = cutoff (Δ*ε^2))
    (ha : ∀ α, aux α .t = affineWordCompanion q t d₀ g α)
    (hz : ∀ z : Cell b, t (event 0 z) = 0)
    (u : ∀ z : Cell b, Input q (affineClock t d₀ g) cut ν N ε M H B (event 0 z)) :
    let W := entranceWordColumn q t d₀ g
    let G := PressureEnergy.Solution.graph q cut ν
    let low := fun α => LowerMaterial.current G (W α) t d₀ g
    let high := fun α => affineColumnCurrent q (W α) t d₀ g
    let m := cutMinimum b (q.J ∘ affineClock t d₀ g)
    part b (Hierarchy.lower N) low m 0 + part b (topWords Index N) high m 0 +
      part b (Hierarchy.positive N) aux m 0 ≤ initialCost N M H B Δ * ε^2 := by
  intro W G low high m
  obtain ⟨hm,hmin⟩ := minimum_on_entry u
  have pay (α : Word) (hα : α ∈ Hierarchy.positive N) (z : Cell b) :
      ‖m 0^(2*power α) * (if α.length = N then high α .t (event 0 z)
        else low α .t (event 0 z))‖ ≤ wordPrice M H B ∧
      ‖m 0^(2*power α) * aux α .t (event 0 z)‖ ≤ wordPrice M H B := by
    obtain ⟨hp,hn⟩ := (Hierarchy.mem_positive (by omega : 0 < N)).mp hα
    exact (actual_rows q cut ν t d₀ g aux ha _ (hz z) α).price
      (u z) he hN hp hn hm (hmin z)
  have lower : part b (Hierarchy.lower N) low m 0 ≤
      (Hierarchy.lower N).card * (wordPrice M H B * volume.real (Icc b.lo b.hi)) := by
    apply part_le hχ
    intro α hα z
    simpa only [if_neg (Hierarchy.below hα).ne] using
      (pay α (Finset.mem_union_left _ hα) z).1
  have upper : part b (topWords Index N) high m 0 ≤
      (topWords Index N).card * (wordPrice M H B * volume.real (Icc b.lo b.hi)) := by
    apply part_le hχ
    intro α hα z
    simpa only [if_pos (StripNorm.mem_topWords.mp hα)] using
      (pay α (Finset.mem_union_right _ hα) z).1
  have other : part b (Hierarchy.positive N) aux m 0 ≤
      (Hierarchy.positive N).card * (wordPrice M H B * volume.real (Icc b.lo b.hi)) :=
    part_le hχ fun α hα z => (pay α hα z).2
  refine (add_le_add (add_le_add lower upper) other).trans_eq ?_
  rw [cell_volume hl hu, initialCost]
  ring

theorem initial_small (N : ℕ) (M H B Δ : ℝ) {E : ℝ} (hE : 0 < E) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, initialCost N M H B Δ * ε^2 < E :=
  eventually_nhdsWithin_of_eventually_nhds
    ((show ContinuousAt (fun ε : ℝ => initialCost N M H B Δ * ε^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hE))

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.actual_rows
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.parts_price
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.initial_small
