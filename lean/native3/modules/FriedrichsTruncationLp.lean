import FriedrichsTruncationBound
import FriedrichsRemainderNorm

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain
open scoped ContDiff ENNReal Topology
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single truncation multiplier bound for all radii at least one.
It also applies to any restricted measure, with no contribution from
data outside the region of integration. -/
theorem cylinderTruncate_uniform_jet_Lp (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ (μ : Measure (Cylinder3 p q))
      (u : Cylinder3 p q → E), ContDiff ℝ ∞ (u ∘ cover3) →
      (∀ β : List (Fin 3), β.length ≤ n → MemLp (cylinderJet ax β u) 2 μ) →
      ∀ α : List (Fin 3), α.length ≤ n →
      eLpNorm (cylinderJet ax α (cylinderTruncate R u)) 2 μ ≤ ENNReal.ofReal C *
        ∑ β ∈ StripNorm.words (Fin 3) n, eLpNorm (cylinderJet ax β u) 2 μ := by
  classical
  obtain ⟨M,hM,hMb⟩ := cutoff_mixed_uniform n
  refine ⟨2 ^ n * M,by positivity,?_⟩
  intro R hR μ u hu hLp α hα
  apply norm_le_positive_jet_sum (StripNorm.words (Fin 3) n) (fun β => cylinderJet ax β u)
    (fun β hβ => hLp β (StripNorm.mem_words.mp hβ)) (by positivity)
  filter_upwards with x
  let z := cylinderSection x
  let N := ∑ β ∈ StripNorm.words (Fin 3) n, ‖cylinderJet ax β u x‖
  have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hB (β : List (Fin 3)) (hβ : β.length ≤ α.length) :
      ‖mixed ax β (u ∘ cover3) z‖ ≤ N := by
    change ‖cylinderJet ax β u x‖ ≤ N
    exact Finset.single_le_sum (fun b _ => norm_nonneg (cylinderJet ax b u x))
      (StripNorm.mem_words.mpr (hβ.trans hα))
  have h := mixed_smul_pointwise_bound α z hM hN
    ((dataBump.contDiff.comp ((contDiff_apply ℝ ℝ 0).div_const R))) hu
    (fun β hb => hMb R hR β (hb.trans hα) z) hB
  change ‖mixed ax α (fun y : Point 2 => dataBump (y 0/R) • u (cover3 y)) z‖ ≤
    (2 ^ n * M) * N
  calc
    _ ≤ 2 ^ α.length * (M*N) := h
    _ ≤ 2 ^ n * (M*N) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hα) (mul_nonneg hM hN)
    _ = _ := by ring

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderTruncate_uniform_jet_Lp

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain
open scoped ContDiff ENNReal
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cylinderTruncate_uniform_squared_jet_sum (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ (μ : Measure (Cylinder3 p q))
      (u : Cylinder3 p q → E), ContDiff ℝ ∞ (u ∘ cover3) →
      (∀ β : List (Fin 3), β.length ≤ n → MemLp (cylinderJet ax β u) 2 μ) →
      (∑ β ∈ StripNorm.words (Fin 3) n,
        (eLpNorm (cylinderJet ax β (cylinderTruncate R u)) 2 μ).toReal ^ 2) ≤
        C * (∑ β ∈ StripNorm.words (Fin 3) n, (eLpNorm (cylinderJet ax β u) 2 μ).toReal) ^ 2 := by
  classical
  obtain ⟨C,hC,hComp⟩ := cylinderTruncate_uniform_jet_Lp (p := p) (q := q) (E := E) n
  let W := StripNorm.words (Fin 3) n
  refine ⟨(W.card : ℝ)*C^2,by positivity,?_⟩
  intro R hR μ u hu hLp
  let F := fun β : List (Fin 3) => eLpNorm (cylinderJet ax β u) 2 μ
  have hF (β : List (Fin 3)) (hb : β ∈ W) : F β ≠ ⊤ :=
    (hLp β (StripNorm.mem_words.mp hb)).eLpNorm_ne_top
  have hs : ∑ β ∈ W, F β ≠ ⊤ := ENNReal.sum_ne_top.mpr hF
  have hm : ENNReal.ofReal C * ∑ β ∈ W, F β ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  have hnorm (β : List (Fin 3)) (hb : β ∈ W) :
      (eLpNorm (cylinderJet ax β (cylinderTruncate R u)) 2 μ).toReal ≤
        C * ∑ β ∈ W, (F β).toReal := by
    have hi := ENNReal.toReal_mono hm (hComp R hR μ u hu hLp β (StripNorm.mem_words.mp hb))
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,ENNReal.toReal_sum hF] using hi
  calc
    _ ≤ ∑ _β ∈ W, (C * ∑ β ∈ W, (F β).toReal)^2 :=
      Finset.sum_le_sum (fun b hb => pow_le_pow_left₀ ENNReal.toReal_nonneg (hnorm b hb) 2)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderTruncate_uniform_squared_jet_sum
