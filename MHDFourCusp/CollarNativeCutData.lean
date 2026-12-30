import MHDFourCusp.CollarCenteredCutoff
import MHDFourCusp.CollarScaledSystem

/-! Data for the normalized MHD local solve. The amplitude coordinate
is cut off with the field, so it stays small while the rescaled field
only needs a fixed bound. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CollarScaled
open Cusp Cusp.FullShear Cusp.Chain Cusp.LocalConstruction Set Strip MeasureTheory
open scoped ContDiff Topology
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

def cutoffRange (K a : ℝ) : Set Aux :=
  (Aug.coords (E := State) (W := ℝ)).symm ''
    (Metric.closedBall (0:State) K ×ˢ Icc 0 a)

theorem cutoffRange_compact (K a : ℝ) : IsCompact (cutoffRange K a) :=
  ((isCompact_closedBall _ _).prod isCompact_Icc).image (Aug.coords.symm.continuous)

theorem cutoffRange_decode {K a η : ℝ} (hK : 0 ≤ K) (ha : a*K < η) :
    cutoffRange K a ⊆ decode ⁻¹' Metric.ball rest η := by
  rintro _ ⟨⟨v,b⟩,h,rfl⟩
  obtain ⟨hv,hb⟩ := h
  change dist (decode (Aug.pair v b)) rest < η
  have hv' : ‖v‖ ≤ K := by simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  rw [decode,Aug.physical_pair,Aug.passive_pair,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact (mul_le_mul hb.2 hv' (norm_nonneg _) (hb.1.trans hb.2)).trans_lt ha

theorem centeredCut_range {r K a ε : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (he : ε ∈ Icc 0 a) (u : Point 2 → Aux)
    (h : ∀ x : Point 2, |x 0| ≤ 2*r → ‖Aug.physical (u x)‖ ≤ K ∧ Aug.passive (u x) = ε) :
    ∀ x, centeredCut r u x ∈ cutoffRange K a := by
  intro x
  let b := centeredBump r x
  have hb₀ : 0 ≤ b := dataBump.nonneg
  have hb₁ : b ≤ 1 := dataBump.le_one
  by_cases hx : |x 0| ≤ 2*r
  · obtain ⟨hv,ha⟩ := h x hx
    refine ⟨(b • Aug.physical (u x),b*ε),⟨?_,?_⟩,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb₁).trans hv
    · exact ⟨mul_nonneg hb₀ he.1,(mul_le_of_le_one_left he.1 hb₁).trans he.2⟩
    · change Aug.pair _ _ = centeredCut r u x
      apply Aug.state_ext
      · simp [centeredCut,b]
      · simp [centeredCut,b,ha]
  · have hz := centeredBump_zero hr (lt_of_not_ge hx).le
    refine ⟨(0,0),⟨?_,⟨le_rfl,he.1.trans he.2⟩⟩,?_⟩
    · simpa using hK
    · change Aug.pair 0 0 = centeredCut r u x
      simp only [centeredCut,hz,zero_smul]
      apply Aug.state_ext <;> simp

theorem normalized_cut_data {r K A a : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (n : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ (u : Point 2 → Aux) (ε : ℝ), ε ∈ Icc 0 a →
      (∀ x : Point 2, |x 0| ≤ 2*r → ContDiffAt ℝ ∞ u x) →
      (∀ x : Point 2, |x 0| ≤ 2*r → ∀ β : List (Fin 3), β.length ≤ n → ‖mixed ax β u x‖ ≤ A) →
      (∀ x : Point 2, |x 0| ≤ 2*r → u (x+p • ax 1) = u x) →
      (∀ x : Point 2, |x 0| ≤ 2*r → u (x+q • ax 2) = u x) →
      (∀ x : Point 2, |x 0| ≤ 2*r → ‖Aug.physical (u x)‖ ≤ K ∧ Aug.passive (u x) = ε) →
      ∃ U : Cylinder3 p q → Aux, ContDiff ℝ ∞ (U ∘ cover3) ∧
        (∀ x : Point 2, |x 0| ≤ r → U (cover3 x) = u x) ∧
        (∃ S ≥ (1:ℝ), cylinderTruncate S U = U) ∧
        (∀ β, β.length ≤ n → MemLp (cylinderJet ax β U) 2 volume) ∧
        (∑ β ∈ StripNorm.words (Fin 3) n, (eLpNorm (cylinderJet ax β U) 2 volume).toReal) ≤ M ∧
        (∀ x, U x ∈ cutoffRange K a) := by
  obtain ⟨M,hM,h⟩ := centeredCut_cylinder (p := p) (q := q) (E := Aux) hr n A hA
  refine ⟨M,hM,?_⟩
  intro u ε he hs hj hp hq hb
  obtain ⟨U,hU,hsU,htrace,htr,hmem,hbudget⟩ := h u hs hj hp hq
  refine ⟨U,hsU,htrace,htr,hmem,hbudget,?_⟩
  intro x
  have hx := congrFun hU (cylinderSection x)
  change U (cover3 (cylinderSection x)) = _ at hx
  rw [cover3_cylinderSection] at hx
  rw [hx]
  exact centeredCut_range hr hK he u hb _

end MHDFourCusp.MHD.CollarScaled
end
#print axioms MHDFourCusp.MHD.CollarScaled.normalized_cut_data
