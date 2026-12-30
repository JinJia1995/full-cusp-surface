import MHDFourCusp.TiltedJointSide
import MHDFourCusp.TiltedJointTop

/-!
# Charging only the fine pressure rows at the top

The local and metric costs are fixed before N is chosen. The rough
terms are integrable, so their constant can depend on N. The same
separation is made before taking the sum over words.
-/
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 3800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open PressureEnergy (totalDiv)
open Recovery.Product
open StripNorm (topWords topPower)
open LowerMaterial (MetricDerivative)
open Closing (combinedRate)

variable (k : Cut)

def roughRate (M L A P B R : ℝ) :=
  (topWords Index k.N).card * (roughCost A P B * Real.sqrt (L*StripNorm.testedCost M L) * R)

def weakRows (m ε R : ℝ) (x : Point) :=
  ∀ α ∈ topWords Index k.N, m ^ (power α + 3/10) * (Real.sqrt (k.q.J (k.F x)) *
    rowNorm ε (k.err α x)) ≤ R*k.packed ε m x

def localTest (M L P A B T : ℝ) : Prop :=
  ∀ {k : Cut} {x : Point} {m ε c K C : ℝ}, k.Core x m ε M L c P A B K C →
    k.Germs x → ∀ α : Word, |k.localWork α x| ≤ T*ε/m * k.highFlux α .t x

variable {k} {x : Point} {m ε M L c P A B K C H T R v L₀ c₀ : ℝ}

theorem local_test_exists (hL : 0 ≤ L) (hP : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B) (M : ℝ) :
    ∃ T ≥ 0, localTest M L P A B T :=
  local_work_uniform M L P A B hL hP hA hB

theorem top_power {α : Word} (hα : α ∈ topWords Index k.N) :
    power α = topPower 3 k.N none α := by
  unfold power StripNorm.lowPower topPower
  rw [StripNorm.mem_topWords.mp hα]

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem top_cost (hg : k.Germs x) (hN : 0 < k.N)
    (hH : 0 ≤ H) (hf : MetricDerivative k.G (k.F x) (H*ε))
    (ht : localTest M L P A B T) (hr : k.weakRows m ε R x) (v L₀ : ℝ) :
    k.ordinaryTop m v (L₀+(T+defectCost L P A B H)*ε) x ≤ k.fineExcess m v L₀ x +
      k.roughRate M L A P B R * m^(-(3:ℝ)/10) * (k.packed ε m x)^2 := by
  let r := roughCost A P B * Real.sqrt (L*StripNorm.testedCost M L) * R
  let E := r * m^(-(3:ℝ)/10) * (k.packed ε m x)^2
  have hh : k.roughRate M L A P B R * m^(-(3:ℝ)/10) * (k.packed ε m x)^2 =
      ∑ _α ∈ topWords Index k.N, E := by
    rw [Finset.sum_const,nsmul_eq_mul]
    unfold roughRate E r
    ring
  rw [hh]
  unfold ordinaryTop fineExcess work topCharge topCurl
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro α ha
  have hd := h.equation_top hg α
  have hp := top_power ha
  have hw := Real.rpow_nonneg h.transport.weight.le (2*power α)
  have hu : m ^ (2*power α) * k.roughWork α x ≤ E :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hw).trans (h.rough hN ha (hr α ha))
  have ha₀ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ht h hg α)) hw
  have hb₀ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.defect hH hf α)) hw
  rw [← hp,hd]
  simp only [div_eq_mul_inv] at ha₀ hb₀ ⊢
  linarith only [hu,ha₀,hb₀]

theorem fine_only (hg : k.Germs x) (hN : 0 < k.N)
    (hH : 0 ≤ H) (hf : MetricDerivative k.G (k.F x) (H*ε))
    (ht : localTest M L P A B T) (hr : k.weakRows m ε R x)
    (hR : 0 ≤ R) {H₉ H₄ H₁ : ℝ}
    (hh : k.fineExcess m v L₀ x + work (Hierarchy.positive k.N) k.auxFlux m x ≤
      k.retained m c₀ x + combinedRate H₉ H₄ H₁ m * (k.packed ε m x)^2) :
    k.ordinaryTop m v (L₀+(T+defectCost L P A B H)*ε) x +
      work (Hierarchy.positive k.N) k.auxFlux m x ≤ k.retained m c₀ x +
      combinedRate H₉ H₄ (H₁+k.roughRate M L A P B R) m * (k.packed ε m x)^2 := by
  have hm := h.transport.weight
  have hm₁ := h.transport.spacing.trans h.transport.upper
  have hw : m ^ (-(3:ℝ)/10) ≤ m ^ (-(1:ℝ)/2) :=
    Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by norm_num)
  have hp := zero_le_one.trans h.transport.coeff.one
  have hA : 0 ≤ A := (norm_nonneg (Top.A k.q (k.F x))).trans h.transport.metric
  have hB := h.transport.bound.nonneg
  have hs : 0 ≤ k.roughRate M L A P B R := by unfold roughRate roughCost; positivity
  have hw' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hs)
    (sq_nonneg (k.packed ε m x))
  have ht₀ := h.top_cost hg hN hH hf ht hr v L₀
  unfold combinedRate at hh ⊢
  linarith only [hw',ht₀,hh]

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.fine_only
