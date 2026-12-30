import MHDFourCusp.TiltedHighCutSup
import MHDFourCusp.TiltedInteriorStateTame

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology MeasureTheory
open PressureRows (Chart)
open PressureEnergy (Box event)
open Recovery.Product
open scoped ContDiff

/-- Above order thirteen the half-order supremum has a spare
tenth of a spacing power after the two Sobolev derivatives. -/
theorem normalized_low_cut_power_reserve (β : Word) (hβ : 14 ≤ β.length) :
    Weights.b (Weights.s₀ 3) (β.length+2) (β.count none) + (1/2 : ℝ) + 1/10 ≤ low β := by
  have hlen : (14:ℝ) ≤ β.length := by exact_mod_cast hβ
  have hdeg : 63/5 ≤ degree β := by
    have hl := degree_lo β
    linarith
  have hp : Weights.b (Weights.s₀ 3) (β.length+2) (β.count none) =
      max 0 (degree β-87/5) := by
    norm_num [Weights.b,Weights.s₀,Weights.sob,degree,Weights.degree]
    congr 1
    ring
  rw [hp,low]
  by_cases hh : 0 ≤ degree β-87/5
  · rw [max_eq_right hh,max_eq_right (by linarith : 0 ≤ degree β-12)]
    linarith
  · rw [max_eq_left (le_of_not_ge hh),max_eq_right (by linarith : 0 ≤ degree β-12)]
    linarith

/-- A prefix whose spacing has not grown from the entrance scale
can spend two amplitude factors and still retain the cut reserve. -/
theorem higher_low_spacing_pays_units {m ε B : ℝ}
    (hm : 0 ≤ m) (he : 0 ≤ ε) (hB : 0 ≤ B)
    (hsmall : B ^ (1/10 : ℝ) * ε^3 ≤ 1) (hcap : m ≤ B*ε^50) :
    m ^ (1/10 : ℝ) ≤ ε*ε := by
  have hp : (ε^50) ^ (1/10 : ℝ) = ε^5 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul he]
    change ε ^ ((50:ℝ)*(1/10:ℝ)) = ε^5
    have h : (50:ℝ)*(1/10:ℝ) = 5 := by norm_num
    rw [h]
    exact Real.rpow_natCast ε 5
  calc
    _ ≤ (B*ε^50) ^ (1/10 : ℝ) :=
      Real.rpow_le_rpow hm hcap (by norm_num)
    _ = B ^ (1/10 : ℝ) * ε^5 := by
      rw [Real.mul_rpow hB (pow_nonneg he _) ,hp]
    _ = (B ^ (1/10 : ℝ) * ε^3)*(ε*ε) := by ring
    _ ≤ _ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsmall (mul_nonneg he he)

/-- Use the uncut packed mass to obtain the normalized low-jet
envelope for the higher half-order words. No normalized low-jet
bootstrap is used here. The tenth-power reserve pays both
amplitude conversions. -/
theorem cut_normalized_higher_low_jet_from_energy (b : Box)
    (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (F : Point → Point) (s m ε E : ℝ) (N : ℕ) (U : Set Point),
      0 < m → m ≤ 1 → 0 < ε → ε ≤ 1 → m ^ (1/10 : ℝ) ≤ ε*ε →
      (∀ z : Cell b, m ≤ q.J (F (event s z))) →
      (∀ z : Cell b, q.J (F (event s z)) ≤ 1) →
      IsOpen U → (∀ z : Cell b, event s z ∈ U) → ContDiffOn ℝ ∞ (state q ∘ F) U →
      Integrable (fun z : Cell b => pulledScaledDensity q F ε N m (event s z))
        (Cusp.Cell.cellVolume b.lo b.hi) →
      (∫ z : Cell b, pulledScaledDensity q F ε N m (event s z)
        ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E →
      ∀ (z : Cell b) (β : Word), 14 ≤ β.length → 2*β.length ≤ N+1 →
        m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) (event s z)‖ ≤ C * Real.sqrt E := by
  obtain ⟨C,hC,hcut⟩ := cut_high_word_from_scaled_energy b hwidth
  refine ⟨C,hC,?_⟩
  intro q F s m ε E N U hm hm₁ he he₁ hmε hj hj1 ho hu hs hI hM z β hβ hN
  let x := event s z
  let a := Weights.b (Weights.s₀ 3) (β.length+2) (β.count none)
  let w := pulledStateJet q F β x
  let wN := jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x
  have hcut₀ := hcut q F s m ε N U β hm hm₁ (by omega) (by omega) hj hj1 ho hu hs hI z
  change Real.sqrt m * ‖(m ^ a) • lowCutScale ε w‖ ≤ _ at hcut₀
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hm.le _)] at hcut₀
  have hsx : ContDiffAt ℝ ∞ (state q ∘ F) x := hs.contDiffAt (ho.mem_nhds (hu z))
  have hNrm : LowerMatrix.normalized ε ∘ state q ∘ F =
      fun y => (ε⁻¹ • inputUnits ε) (state q (F y)) :=
    funext fun y => normalized_inputUnits ε he.ne' _
  have hwN : wN = ε⁻¹ • inputUnits ε w := by
    unfold wN
    rw [hNrm]
    exact jet_linear hsx (ε⁻¹ • inputUnits ε) β
  have hnorm : ε * ‖wN‖ ≤ ‖w‖ := by
    rw [hwN,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),← mul_assoc,
      mul_inv_cancel₀ he.ne',one_mul]
    refine (inputUnits_norm ε he.le he₁ _).trans ?_
    simp only [SmallDensity.scaled,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    have h₀ : 0 ≤ max |w.2.1.1| ‖w.2.1.2‖ := (abs_nonneg _).trans (le_max_left _ _)
    exact max_le_max le_rfl (max_le_max (mul_le_of_le_one_left h₀ he₁) le_rfl)
  have hconv : m ^ (1/10 : ℝ) * ‖wN‖ ≤ ‖lowCutScale ε w‖ := calc
    _ ≤ (ε*ε)*‖wN‖ := mul_le_mul_of_nonneg_right hmε (norm_nonneg _)
    _ = ε*(ε*‖wN‖) := by ring
    _ ≤ ε*‖w‖ := mul_le_mul_of_nonneg_left hnorm he.le
    _ ≤ _ := lowCutScale_norm_lower he he₁ w
  have hpow := normalized_low_cut_power_reserve β hβ
  change m ^ low β * ‖wN‖ ≤ _
  calc
    _ ≤ m ^ (a+1/2+1/10) * ‖wN‖ :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hm hm₁ hpow) (norm_nonneg _)
    _ = (Real.sqrt m * m ^ a) * (m ^ (1/10 : ℝ) * ‖wN‖) := by
      rw [Real.rpow_add hm,Real.rpow_add hm,Real.sqrt_eq_rpow]; ring
    _ ≤ (Real.sqrt m * m ^ a) * ‖lowCutScale ε w‖ :=
      mul_le_mul_of_nonneg_left hconv (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact hcut₀.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) hC)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.cut_normalized_higher_low_jet_from_energy
