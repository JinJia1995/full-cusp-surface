import MHDFourCusp.TiltedSignedSpacing

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The off-time singleton inputs and interior hits, with each clock
coefficient differentiated in the actual evaluation coordinates. -/
def clockOther (α : Word) (A : Point → Grad E →L[ℝ] F)
    (Q : Point → E) (x : Point) : F :=
  α.count none • step none A x
    (fun i => if i = none then 0 else jet (α.erase none) (gradient Q) x i) +
  ∑ i ∈ Finset.univ.erase (none : Index), single α A (gradient Q) x i

theorem clock_singletons (Q : Point → E) {x : Point}
    (hq : ContDiffAt ℝ ∞ Q x) (α : Word) (A : Point → Grad E →L[ℝ] F) :
    (∑ i, single α A (gradient Q) x i) =
      α.count none • step none A x (Pi.single none (jet α Q x)) + clockOther α A Q x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (none : Index)), clockOther, ← add_assoc]
  congr 1
  unfold single
  by_cases ht : none ∈ α
  · have hp : jet (α.erase none) (gradient Q) x =
        Pi.single none (jet α Q x) +
          (fun i => if i = none then 0 else jet (α.erase none) (gradient Q) x i) := by
      funext j
      cases j with
      | none => simp [jet_gradient hq, restore hq ht]
      | some j => simp
    rw [← smul_add, ← map_add, ← hp]
  · simp [List.count_eq_zero_of_not_mem ht]

/-- Differentiating an explicitly coordinate-dependent principal
matrix puts the unique time-column singleton on the right with minus
the number of time letters. No coefficient is held fixed here. -/
theorem clock_commuted_source (Q : Point → E) (A : Point → Grad E →L[ℝ] F)
    (source : Point → F) (x : Point) (α : Word)
    (hq : ContDiffAt ℝ ∞ Q x) (hA : ContDiffAt ℝ ∞ A x)
    (he : (fun z => A z (gradient Q z)) =ᶠ[𝓝 x] source)
    (hn : 2 ≤ α.length) :
    A x (gradient (jet α Q) x) =
      jet α source x - jet α A x (gradient Q x) -
      α.count none • step none A x (Pi.single none (jet α Q x)) -
      clockOther α A Q x - interior 2 α A (gradient Q) x := by
  have hz := leibniz hA (gradient_smooth hq) α
  rw [separate,commute_gradient hq α,singletons (gradient_smooth hq),
    clock_singletons Q hq,endpoint hn] at hz
  have ht := eq_sub_of_add_eq (hz.symm.trans (jet_congr he α).self_of_nhds)
  rw [ht]
  abel

namespace Recovery.Product

/-- Energy pairing after substituting the joint principal symbol, with
the sign of compression and the unaltered mixed remainder. -/
theorem clock_signed_pair_bound
    (η P T ζ b q₀ pz pb cross rem J compression : ℝ) (n : ℕ)
    (qpos : 0 < q₀) (hJ : 0 < J) (hc : 0 ≤ compression)
    (hZ : q₀ * ζ^2 ≤ pz) (hB : q₀ * b^2 ≤ pb)
    (hT : η * T ≤ q₀ / 2) (hx : |cross| ≤ η * b * (P * ζ + T * b)) :
    2 * (n : ℝ) * compression * (pz + rem + cross) ≤
      2 * (n : ℝ) * (compression / J) *
        (1 + η^2 * P^2 / (2 * q₀^2)) * (J * (pz + pb)) +
      2 * (n : ℝ) * compression * |rem| := by
  let k := η^2 * P^2 / (2 * q₀^2)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hpb : 0 ≤ pb := (mul_nonneg qpos.le (sq_nonneg b)).trans hB
  have hkb : 0 ≤ k * pb := mul_nonneg hk hpb
  have hcross := (le_abs_self cross).trans (clock_pair_quadratic_loss η P T ζ b q₀ pz pb cross
    qpos hZ hB hT hx)
  change cross ≤ pb + k * pz at hcross
  have hbase : pz + rem + cross ≤ (1 + k) * (pz + pb) + |rem| := by
    rw [add_mul,one_mul,mul_add]
    linarith only [hcross,hkb,le_abs_self rem]
  have hf : 0 ≤ 2 * (n : ℝ) * compression := by positivity
  have hs := mul_le_mul_of_nonneg_left hbase hf
  have he : 2 * (n : ℝ) * (compression / J) * (1 + k) * (J * (pz + pb)) =
      2 * (n : ℝ) * compression * ((1+k)*(pz+pb)) := by
    field_simp [ne_of_gt hJ]
    <;> ring
  change _ ≤ 2 * (n : ℝ) * (compression / J) * (1 + k) * (J * (pz + pb)) + _ 
  rw [he,← mul_add]
  exact hs

end Recovery.Product
end MHDFourCusp.MHD.PressureWord
