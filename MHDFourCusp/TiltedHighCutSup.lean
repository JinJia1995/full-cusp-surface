import MHDFourCusp.TiltedLowWordDrift
import MHDFourCusp.PressureChain

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology MeasureTheory
open PressureRows (Chart)
open PressureEnergy (Box event vec)
open Recovery.Product (pulledStateJet pulledScaledDensity pulledScaledSize)
open scoped ContDiff

private theorem high_cut_jet_append (α β : Word) (f : Point → Q) :
    jet (α++β) f = jet β (jet α f) := by
  induction α generalizing f with
  | nil => rfl
  | cons j α ih =>
    rw [List.cons_append,jet_cons,jet_cons,ih]

theorem cut_high_word_from_scaled_energy (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (F : Point → Point) (s m ε : ℝ) (N : ℕ)
      (U : Set Point) (β : Word),
      0 < m → m ≤ 1 → 0 < β.length → β.length + 2 ≤ N →
      (∀ z : Cell b, m ≤ q.J (F (event s z))) →
      (∀ z : Cell b, q.J (F (event s z)) ≤ 1) →
      IsOpen U → (∀ z : Cell b, event s z ∈ U) → ContDiffOn ℝ ∞ (state q ∘ F) U →
      Integrable (fun z : Cell b => pulledScaledDensity q F ε N m (event s z))
        (Cusp.Cell.cellVolume b.lo b.hi) →
      ∀ z : Cell b,
        Real.sqrt m * ‖(m ^ Weights.b (Weights.s₀ 3) (β.length+2) (β.count none)) •
          lowCutScale ε (pulledStateJet q F β (event s z))‖ ≤
        C * Real.sqrt (∫ y : Cell b, pulledScaledDensity q F ε N m (event s y)
          ∂Cusp.Cell.cellVolume b.lo b.hi) := by
  obtain ⟨C,hC,h⟩ := cut_minimum_weighted_sobolev b hwidth
  refine ⟨C,hC,?_⟩
  intro q F s m ε N U β hm hm₁ hβ hN hj hj1 ho hu hs hInt z
  let L := fun y : Cell b => event s y
  have hL : Continuous L := Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
  let z₀ : Cell b := ⟨b.lo,left_mem_Icc.mpr b.sides⟩
  obtain ⟨f,hf,hEq⟩ := extend_smooth_near_compact (state q ∘ F)
    (isCompact_range hL) ⟨L z₀,⟨z₀,rfl⟩⟩ ho (by rintro _ ⟨y,rfl⟩; exact hu y) hs
  let p := Weights.b (Weights.s₀ 3) (β.length+2) (β.count none)
  let T : Q →L[ℝ] Q := (m ^ p) • lowCutScale ε
  let fP := T ∘ f
  have hfP : ContDiff ℝ ∞ fP := T.contDiff.comp hf
  have hjet : ContDiff ℝ ∞ (jet β fP) :=
    contDiff_iff_contDiffAt.mpr fun _ => jet_smooth hfP.contDiffAt β
  have hG (α : Word) (y : Cell b) :
      jet α (jet β fP) (event s y) =
        T (pulledStateJet q F (β++α) (event s y)) := by
    rw [← high_cut_jet_append]
    change jet (β++α) (fun p => T (f p)) (event s y) = _
    rw [jet_linear hf.contDiffAt T]
    exact congrArg T ((jet_congr (hEq (L y) ⟨y,rfl⟩) (β++α)).self_of_nhds)
  have hG₀ := hG [] z
  rw [List.append_nil] at hG₀
  change jet β fP (event s z) = _ at hG₀
  change Real.sqrt m * ‖T (pulledStateJet q F β (event s z))‖ ≤ _
  rw [← hG₀]
  apply h s m _ (fun y => q.J (F (event s y))) (jet β fP) hm.le hj hjet _ z
  intro α hα ht
  have hJc : Continuous (fun y : Cell b => q.J (F (event s y))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hs.contDiffAt (ho.mem_nhds (hu y))).snd.fst.fst.continuousAt.comp
      (f := L) hL.continuousAt
  have hCj := (Composition.smooth Cartesian.e α hjet).continuous.comp hL
  have hIntJ : Integrable (fun y : Cell b =>
      q.J (F (event s y)) * ‖jet α (jet β fP) (event s y)‖^2)
      (Cusp.Cell.cellVolume b.lo b.hi) :=
    (hJc.mul (hCj.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨hIntJ, integral_mono hIntJ hInt fun y => ?_⟩
  rw [hG]
  have hlam : 0 < (β++α).length := by simp only [List.length_append]; omega
  have hn : (β++α).length ≤ N := by simp only [List.length_append]; omega
  have hcnt : (β++α).count none = β.count none := by
    rw [List.count_append, List.count_eq_zero_of_not_mem ht, add_zero]
  have hp : Recovery.Product.power (β++α) ≤ p := by
    rw [Recovery.Product.power,StripNorm.lowPower,Bootstrap.exponent,Top.count_eq,Top.count,hcnt]
    exact Weights.b_mono _ (by simp only [List.length_append,Nat.cast_add]; exact_mod_cast (Nat.add_le_add_left hα β.length)) le_rfl
  have hJy : 0 ≤ q.J (F (event s y)) := hm.le.trans (hj y)
  have hD : 0 ≤ pulledScaledDensity q F ε N m (event s y) := by
    refine Finset.sum_nonneg fun γ _ =>
      mul_nonneg (Real.rpow_nonneg hm.le _) ?_
    exact (StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJy)
  have hraw := (Recovery.Product.pulled_scaled_geometry_and_state q F ε (event s y)
    hm hJy (hj1 y) hlam hn).2
  have hweighted := Recovery.Product.weaken hm hm₁ hp
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hraw
  change q.J (F (event s y)) *
    ‖(m ^ p) • lowCutScale ε (pulledStateJet q F (β++α) (event s y))‖^2 ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hm.le _)]
  have hsq := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg hm.le _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    hweighted 2
  rw [pulledScaledSize,Real.sq_sqrt hD,mul_pow,mul_pow,Real.sq_sqrt hJy] at hsq
  rw [mul_pow, ← mul_assoc]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hsq

/-- Obtain the composition supremum bounds on a genuine fixed cut.
The only low-order input is a raw bound through order thirteen, supplied
by the low-word drift estimate. A tenth of the available spacing power
pays the amplitude conversion in the high Sobolev factors. -/
theorem cut_composition_sup_from_energy (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (F : Point → Point) (s m ε B₀ E : ℝ) (N : ℕ) (U : Set Point),
      0 < m → m ≤ 1 → 0 < ε → ε ≤ 1 → m ^ (1/10 : ℝ) ≤ ε →
      (∀ z : Cell b, m ≤ q.J (F (event s z))) →
      (∀ z : Cell b, q.J (F (event s z)) ≤ 1) →
      IsOpen U → (∀ z : Cell b, event s z ∈ U) → ContDiffOn ℝ ∞ (state q ∘ F) U →
      Integrable (fun z : Cell b => pulledScaledDensity q F ε N m (event s z))
        (Cusp.Cell.cellVolume b.lo b.hi) →
      (∫ z : Cell b, pulledScaledDensity q F ε N m (event s z)
        ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E →
      (∀ z : Cell b, ∀ β : Word, 0 < β.length → β.length ≤ 13 → β.length ≤ N →
        ‖jet β (state q ∘ F) (event s z)‖ ≤ B₀) →
      ∀ z : Cell b, Products.Sup N m (max 1 (max B₀ (C * Real.sqrt E)))
        (state q ∘ F) (event s z) := by
  obtain ⟨C,hC,hcut⟩ := cut_high_word_from_scaled_energy b hwidth
  refine ⟨C,hC,?_⟩
  intro q F s m ε B₀ E N U hm hm₁ he he₁ hmε hj hj1 ho hu hs hI hM hlo z
  let B := max 1 (max B₀ (C * Real.sqrt E))
  constructor
  · exact le_max_left _ _
  · intro β hβ hb hn
    have hb' : β.length ≤ 13 := by norm_num [Weights.sob] at hb; omega
    exact (hlo z β hβ hb' hn).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro β h14 hn
    have hβ : 0 < β.length := by norm_num [Weights.sob] at h14; omega
    have hn' : β.length+2 ≤ N := by simpa only [show Weights.sob 3 = 2 by decide] using hn
    let p := Weights.b (Weights.s₀ 3) (β.length+2) (β.count none)
    let w := pulledStateJet q F β (event s z)
    have hb := hcut q F s m ε N U β hm hm₁ hβ hn' hj hj1 ho hu hs hI z
    change Real.sqrt m * ‖(m ^ p) • lowCutScale ε w‖ ≤ _ at hb
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hm.le _)] at hb
    have hw : m ^ Products.highLoss β * ‖w‖ ≤ C * Real.sqrt E := calc
      _ = (Real.sqrt m * m ^ p) * (m ^ (1/10 : ℝ) * ‖w‖) := by
        have hp : Products.highLoss β = (1/2 : ℝ) + p + 1/10 := by
          simp only [Products.highLoss,Products.loss,show Weights.sob 3 = 2 by decide,
            Nat.cast_ofNat,p]
          ring
        rw [hp, Real.rpow_add hm, Real.rpow_add hm, Real.sqrt_eq_rpow]
        ring
      _ ≤ (Real.sqrt m * m ^ p) * ‖lowCutScale ε w‖ :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hmε (norm_nonneg _)).trans
            (lowCutScale_norm_lower he he₁ w))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hm.le _))
      _ ≤ C * Real.sqrt E := by
        rw [mul_assoc]
        exact hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) hC)
    have hBw := hw.trans ((le_max_right B₀ _).trans (le_max_right 1 _))
    have hr : 0 < m ^ Products.highLoss β := Real.rpow_pos_of_pos hm _
    change ‖w‖ ≤ B * m ^ (-Products.highLoss β)
    rw [Real.rpow_neg hm.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hBw)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.cut_high_word_from_scaled_energy

#print axioms MHDFourCusp.MHD.PressureWord.Top.cut_composition_sup_from_energy
