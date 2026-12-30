import MHDFourCusp.TiltedRowTopInterior
import MHDFourCusp.TiltedRowTopEndpoint
import MHDFourCusp.TiltedRowTopSpatial
import MHDFourCusp.TiltedRowTopOff

/-!
# The tested top remainder at every order

The first variation in the state variables contributes a multiple of
ε times the state energy without J. Choose this multiple before the
order. All other terms have a common integrable cost, with constants
that can depend on the order and the finite list of low derivatives.
-/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology Set
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

private theorem eight_terms {r : ℝ} (hr : 0 ≤ r) (a b c d e f g h : ℝ) :
    r*|a+b-c+d-e+f+g+h| ≤
      r*|a|+r*|b|+r*|c|+r*|d|+r*|e|+r*|f|+r*|g|+r*|h| := by
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hr
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  exact abs_add_le _ _

theorem top_rest_triangle (h : d.Regular) (α : Word) :
    d.topWeight α * |d.topRestWork α| ≤
      d.topAbs α (d.endpointState α) + d.topAbs α (d.endpointHigher α) +
      d.topAbs α (d.endpointClock α) + d.topAbs α (d.topInterior α) +
      d.topAbs α (d.topCentral α) + d.topAbs α (d.topSpatial α) +
      d.topAbs α (d.topOffTime α) + d.topAbs α (d.topTime α) := by
  rw [d.top_split h α,d.endpoint_split h α,map_sub,map_add]
  exact eight_terms (d.topWeight_nonneg h α) _ _ _ _ _ _ _ _

theorem top_rest_uniform (b : TopBasis) {D : ℝ} {W : Set Q}
    (reg : NormalRows.Region (symbols b.e) b.K W) (hD : 1 ≤ D) :
    ∃ κ, 0 ≤ κ ∧ ∀ (n : TopOrder) (T : ℝ), 1 ≤ n.U → 23 ≤ n.N →
      ∃ C, 0 ≤ C ∧ ∀ v : NativeData, v.basis = b → v.order = n → v.TopRegular D T →
      ∀ α : Word, α.length = v.N →
        v.topWeight α * |v.topRestWork α| ≤
          κ*v.ε*(v.topWeight α*v.topState α) + v.fee C := by
  obtain ⟨κ,hκ,hstate⟩ := endpoint_critical b reg hD
  refine ⟨κ,hκ,?_⟩
  intro n T hu hn
  have hr z hz := reg.smooth z (reg.inside hz)
  have hc := reg.compact
  obtain ⟨A,hA,ha⟩ := higher_uniform b n D T hc hr hu hn hD
  obtain ⟨B,hB,hb⟩ := clock_uniform b n D T hc hr hu hn
  obtain ⟨C,hC,hc'⟩ := interior_uniform b n D T hc hr hu hn
  obtain ⟨E,hE,he⟩ := central_uniform b n D T hn
  obtain ⟨F,hF,hf⟩ := spatial_uniform b n D T hc hr hu hn
  obtain ⟨G,hG,hg⟩ := off_uniform b n D T
  obtain ⟨H,hH,hh⟩ := time_uniform b n D T hn
  refine ⟨A+B+C+E+F+G+H,by positivity,?_⟩
  intro v h₀ h₁ hv α hα
  refine (v.top_rest_triangle hv.regular α).trans ?_
  have h := add_le_add (hstate v T h₀ hv α) (ha v h₀ h₁ hv α hα)
  have h' := add_le_add h (hb v h₀ h₁ hv α hα)
  have i := add_le_add h' (hc' v h₀ h₁ hv α hα)
  have j := add_le_add i (he v h₀ h₁ hv α hα)
  have k := add_le_add j (hf v h₀ h₁ hv α hα)
  have l := add_le_add k (hg v h₀ h₁ hv α hα)
  refine (add_le_add l (hh v h₀ h₁ hv α hα)).trans_eq ?_
  simp only [← fee_add, add_assoc]

theorem top_rest_sum (b : TopBasis) {D : ℝ} {W : Set Q}
    (reg : NormalRows.Region (symbols b.e) b.K W) (hD : 1 ≤ D) :
    ∃ κ, 0 ≤ κ ∧ ∀ (n : TopOrder) (T : ℝ), 1 ≤ n.U → 23 ≤ n.N →
      ∃ C, 0 ≤ C ∧ ∀ v : NativeData, v.basis = b → v.order = n → v.TopRegular D T →
        (∑ α ∈ StripNorm.topWords Index v.N, v.topWeight α * |v.topRestWork α|) ≤
          κ*v.ε*(∑ α ∈ StripNorm.topWords Index v.N, v.topWeight α*v.topState α) +
          v.fee C := by
  obtain ⟨κ,hκ,h⟩ := top_rest_uniform b reg hD
  refine ⟨κ,hκ,?_⟩
  intro n T hu hn
  obtain ⟨C,hC,hh⟩ := h n T hu hn
  refine ⟨(StripNorm.topWords Index n.N).card*C,by positivity,?_⟩
  intro v hb ho hv
  subst n
  refine (Finset.sum_le_sum fun α hα => hh v hb rfl hv α (StripNorm.mem_topWords.mp hα)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  congr 1
  change (StripNorm.topWords Index v.N).card * v.fee C =
    v.fee ((StripNorm.topWords Index v.N).card*C)
  unfold fee
  ring


end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_rest_uniform
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_rest_sum
