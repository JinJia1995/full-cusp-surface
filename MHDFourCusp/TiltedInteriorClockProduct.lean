import MHDFourCusp.EntranceInteriorWeight
import MHDFourCusp.TiltedClockWord

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open Cusp.Commutator (splits)
open scoped ContDiff

section Scalar
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A prescribed smooth clock coefficient can receive all the
coefficient hits without introducing an additive term in the energy.
If no hit remains on A, keep the input factor in the energy even
when it is the shorter word. -/
theorem interior_clock_product
    (l : Point → ℝ) (A : Point → Grad E →L[ℝ] F) (Y : Point → E)
    (x : Point) (α : Word) (N : ℕ) (m T U C Γ : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U) (hC : 0 ≤ C) (hΓ : 0 ≤ Γ)
    (hα : α.length ≤ N) (hp : 1 ≤ power α)
    (hl : ContDiffAt ℝ ∞ l x) (hA : ContDiffAt ℝ ∞ A x) (hY : ContDiffAt ℝ ∞ Y x)
    (hAt : Tame N m T C A x) (hYt : Tame N m T U Y x)
    (hLt : ∀ β : Word, β.length ≤ N → ‖jet β (clockScalar (F := Grad E →L[ℝ] F) l) x‖ ≤ Γ) :
    m ^ (power α - 3/5) *
      ‖interior 2 α (fun y => l y • A y) (gradient Y) x‖ ≤
      (2:ℝ)^N * ((2:ℝ)^N * (Γ*(C*U*T))) := by
  let p := power α - 3/5
  let K := (2:ℝ)^N * (Γ*(C*U*T))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  rw [interior]
  refine sum_splits hα _ hm hK ?_
  intro β γ hs
  dsimp only
  split
  · simpa using (mul_nonneg hΓ (mul_nonneg (mul_nonneg hC hU) hT))
  · rename_i hne
    obtain ⟨_,hb,hg⟩ := interior_order hs hne
    have hlen := (Commutator.order_of_split hs).2
    have htime := split_time hs
    obtain ⟨i,hi⟩ := grad_max hY γ
    let V := jet γ (gradient Y) x
    let M := ContinuousLinearMap.apply ℝ F V
    let Q := clockScalar (F := Grad E →L[ℝ] F) l
    have hlQ : ContDiffAt ℝ ∞ Q x := hl.smul contDiffAt_const
    have hEq : jet β (fun y => l y • A y) x = terms 0 β Q A x := leibniz hlQ hA β
    rw [hEq]
    change m ^ p * ‖M (terms 0 β Q A x)‖ ≤ K
    rw [terms,map_list_sum,List.map_map]
    refine sum_splits (show β.length ≤ N by omega) _ hm (mul_nonneg hΓ (mul_nonneg (mul_nonneg hC hU) hT)) ?_
    intro η δ hd
    have hdlen := (Commutator.order_of_split hd).2
    have hdt := split_time hd
    change m ^ p * ‖(jet η Q x (jet δ A x)) V‖ ≤ Γ*(C*U*T)
    have hη : η.length ≤ N := by omega
    have hδ : δ.length ≤ N := by omega
    have hword : (i :: γ).length ≤ N := by simp only [List.length_cons]; omega
    have hdlo : degree δ + degree (i :: γ) ≤ p + 21 := by
      have hβδ : degree δ ≤ degree β := by
        have h₁ : (δ.length:ℝ) ≤ β.length := by exact_mod_cast (show δ.length ≤ β.length by omega)
        have h₂ : (δ.count none:ℝ) ≤ β.count none := by exact_mod_cast (show δ.count none ≤ β.count none by omega)
        unfold degree Weights.degree
        linarith
      rw [cons_degree]
      have hsplit := split_degree hs
      have htop := (short hp).total
      change degree α + 6/5 ≤ p+21 at htop
      split <;> linarith
    have hγw : power (i :: γ) ≤ p := by
      apply short_le hp
      · simp only [List.length_cons]
        omega
      · rw [List.count_cons]
        split <;> omega
    have hδw : power δ ≤ p := by
      apply short_le hp (by omega)
      omega
    have hbnd : m ^ p * (‖jet δ A x‖ * ‖jet (i :: γ) Y x‖) ≤ C*U*T := by
      by_cases hz : δ = []
      · subst δ
        have hlow := hAt.value
        change ‖jet [] A x‖ ≤ C at hlow
        have hw := weaken hm hm₁ hγw (norm_nonneg _) ((hYt (i::γ) hword).high (by simp))
        calc
          _ = ‖jet [] A x‖ * (m ^ p * ‖jet (i::γ) Y x‖) := by ring
          _ ≤ C * (U*T) :=
            mul_le_mul hlow hw (mul_nonneg (Real.rpow_nonneg hm.le _) (norm_nonneg _)) hC
          _ = _ := by ring
      · have hδp : 0 < δ.length := List.length_pos_iff_ne_nil.mpr hz
        apply split_bound hm hm₁ (norm_nonneg _) (norm_nonneg _) (hAt δ hδ) (hYt (i::γ) hword)
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
        · exact hδw
        · exact hγw
        · exact hdlo
    calc
      _ ≤ m ^ p * ((Γ * ‖jet δ A x‖) * ‖jet (i :: γ) Y x‖) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hm.le _)
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hi (norm_nonneg _) ?_)
        · exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hLt η hη) (norm_nonneg _))
        · positivity
      _ = Γ * (m ^ p * (‖jet δ A x‖ * ‖jet (i :: γ) Y x‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbnd hΓ

end Scalar
end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.interior_clock_product
