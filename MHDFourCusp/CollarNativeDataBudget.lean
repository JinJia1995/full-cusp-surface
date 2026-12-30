import MHDFourCusp.CollarNativeHighSup
import FriedrichsCompactDataJets
import FriedrichsTruncatedData

/-! Fixed longitudinal support turns a uniform pointwise jet bound
into a uniform native cylinder energy budget, with no amplitude or
location dependence. -/
set_option autoImplicit false
noncomputable section
namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Filter Cusp.Chain
open scoped ContDiff Topology ENNReal
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem compact_cylinder_jet_zero (u : Cylinder3 p q → E)
    (R : ℝ) (hR : ∀ x : Cylinder3 p q, R < |x.1| → u x = 0) (α : List (Fin 3))
    (x : Cylinder3 p q) (hx : R < |x.1|) : cylinderJet ax α u x = 0 := by
  let y := cylinderSection x
  have hy : R < |y 0| := hx
  have hC : Continuous (fun z : Point 2 => |z 0|) := (continuous_apply 0).abs
  have hloc : u ∘ cover3 =ᶠ[𝓝 y] (fun _ => (0:E)) := by
    filter_upwards [continuousAt_const.eventually_lt hC.continuousAt hy] with z hz
    exact hR (cover3 z) hz
  unfold cylinderJet
  exact ((Cusp.Germ.mixed_eventuallyEq ax α hloc).eq_of_nhds).trans (congrFun (Reg.mixed_zero ax α) _)

theorem compact_cylinder_truncation (u : Cylinder3 p q → E) (R : ℝ)
    (hR : ∀ x : Cylinder3 p q, R < |x.1| → u x = 0) :
    ∃ S ≥ (1:ℝ), cylinderTruncate S u = u := by
  let S := max 1 R
  have hs : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨S,le_max_left _ _,?_⟩
  funext x
  by_cases hx : |x.1| ≤ S
  · exact cylinderTruncate_inside hs u x hx
  · have hx' : R < |x.1| := (le_max_right _ _).trans_lt (lt_of_not_ge hx)
    simp [cylinderTruncate,hR x hx']

theorem uniform_compact_jet_budget (R A : ℝ) (hA : 0 ≤ A) (n : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ u : Cylinder3 p q → E, ContDiff ℝ ∞ (u ∘ cover3) →
      (∀ x : Cylinder3 p q, R < |x.1| → u x = 0) →
      (∀ β, β.length ≤ n → ∀ x, ‖cylinderJet ax β u x‖ ≤ A) →
      (∀ β, β.length ≤ n → MemLp (cylinderJet ax β u) 2 volume) ∧
      (∑ β ∈ StripNorm.words (Fin 3) n, (eLpNorm (cylinderJet ax β u) 2 volume).toReal) ≤ M := by
  let K : Set (Cylinder3 p q) := Icc (-R) R ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  let g := K.indicator (fun _ => A)
  have hgm : MemLp g 2 volume := memLp_indicator_const 2 hK.measurableSet A (Or.inr hK.measure_lt_top.ne)
  let C := (eLpNorm g 2 volume).toReal
  refine ⟨(StripNorm.words (Fin 3) n).card*C,by positivity,?_⟩
  intro u hu hR hβ
  refine ⟨fun β _ => compact_longitudinal_jet_memLp u hu R hR β,?_⟩
  have h (β : List (Fin 3)) (hb : β.length ≤ n) :
      (eLpNorm (cylinderJet ax β u) 2 volume).toReal ≤ C := by
    apply ENNReal.toReal_mono hgm.eLpNorm_ne_top
    apply eLpNorm_mono_ae_real
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [show g x = A from indicator_of_mem hx _]
      exact hβ β hb x
    · have hx' : R < |x.1| := lt_of_not_ge fun h => hx ⟨abs_le.mp h,mem_univ _⟩
      rw [compact_cylinder_jet_zero u R hR β x hx',norm_zero,show g x = 0 from indicator_of_not_mem hx _]
  calc
    _ ≤ ∑ β ∈ StripNorm.words (Fin 3) n, C :=
      Finset.sum_le_sum (fun β hb => h β (StripNorm.mem_words.mp hb))
    _ = _ := by simp

end Cusp.LocalConstruction
end
#print axioms Cusp.LocalConstruction.uniform_compact_jet_budget
