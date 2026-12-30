import MHDFourCusp.TiltedInteriorActualEstimate


set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Eigen)
open Cusp.Commutator (splits)
open scoped ContDiff

section Scalar
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem lower_clock_product
    (l : Point → ℝ) (A : Point → Grad E →L[ℝ] F) (Y : Point → E)
    (x : Point) (α β₀ : Word) (N : ℕ) (m T U C Γ : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U) (hC : 0 ≤ C) (hΓ : 0 ≤ Γ)
    (hα : α.length ≤ N) (hp : 1 ≤ power α)
    (hβ₀ : β₀.length < α.length) (hβ₀t : β₀.count none ≤ α.count none)
    (hl : ContDiffAt ℝ ∞ l x) (hA : ContDiffAt ℝ ∞ A x) (hY : ContDiffAt ℝ ∞ Y x)
    (hAt : Tame N m T C A x) (hYt : Tame N m T U Y x)
    (hLt : ∀ β : Word, β.length ≤ N → ‖jet β (clockScalar (F := Grad E →L[ℝ] F) l) x‖ ≤ Γ) :
    m ^ (power α - 3/5) *
      ‖terms 1 β₀ (fun y => l y • A y) (gradient Y) x‖ ≤
      (2:ℝ)^N * ((2:ℝ)^N * (Γ*(C*U*T))) := by
  let p := power α - 3/5
  let K := (2:ℝ)^N * (Γ*(C*U*T))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  rw [terms]
  refine sum_splits (show β₀.length ≤ N by omega) _ hm hK ?_
  intro β γ hs
  obtain ⟨hb,hg⟩ := Commutator.order_of_split hs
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
    have hβ₀deg : degree β₀ ≤ degree α := by
      have h₁ : (β₀.length : ℝ) ≤ α.length := by exact_mod_cast hβ₀.le
      have h₂ : (β₀.count none : ℝ) ≤ α.count none := by exact_mod_cast hβ₀t
      unfold degree Weights.degree
      linarith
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


theorem lower_terms_finite_sum {ι E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [DecidableEq ι]
    (s : Finset ι) (A : ι → Point → E →L[ℝ] H)
    (Y : Point → E) (x : Point) (α : Word)
    (hA : ∀ i ∈ s, ContDiffAt ℝ ∞ (A i) x) :
    terms 1 α (fun y => ∑ i ∈ s, A i y) Y x = ∑ i ∈ s, terms 1 α (A i) Y x := by
  induction s using Finset.induction_on with
  | empty => simp [terms,jet_zero,List.map_const,List.sum_replicate]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))]
    simp only [Finset.sum_insert hi,terms,← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro v _
    simp only [jet_add (hA i (Finset.mem_insert_self _ _))
        (ContDiffAt.sum fun j hj => hA j (Finset.mem_insert_of_mem hj)),ContinuousLinearMap.add_apply]

theorem tilted_lower_clock_bound (e : Eigen)
    (z : Point → Q) (g : Point → ℝ) (a : Point → Fin 2 → ℝ) (Y : Point → Q)
    (x : Point) (α β₀ : Word) (N : ℕ) (m T U C P Γ : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U) (hC : 0 ≤ C) (hP : 0 ≤ P) (hΓ : 0 ≤ Γ)
    (hα : α.length ≤ N) (hp : 1 ≤ power α)
    (hβ₀ : β₀.length < α.length) (hβ₀t : β₀.count none ≤ α.count none)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x)
    (hz : ContDiffAt ℝ ∞ (operator e ∘ z) x) (hY : ContDiffAt ℝ ∞ Y x)
    (hAt : Tame N m T C (operator e ∘ z) x) (hYt : Tame N m T U Y x)
    (hMask : ∀ ν, ‖clockMaskCLM ν‖ ≤ P)
    (hClock : ∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) :
    let θ : Point → InterceptParam := fun y => (z y,g y,a y)
    m ^ (power α - 3/5) * ‖terms 1 β₀ (tiltedCoeff e ∘ θ) (gradient Y) x‖ ≤
      4 * ((2:ℝ)^N * ((2:ℝ)^N * (Γ*((C*P)*U*T)))) := by
  intro θ
  let Aν (ν : ClockBranch) : Point → Grad Q →L[ℝ] Rows :=
    fun y => (operator e (z y)).comp (clockMaskCLM ν)
  let lν (ν : ClockBranch) : Point → ℝ := fun y => clockWeight (g y) (a y) ν
  let Rν (ν : ClockBranch) : Point → Grad Q →L[ℝ] Rows := fun y => lν ν y • Aν ν y
  have hAν (ν : ClockBranch) : ContDiffAt ℝ ∞ (Aν ν) x :=
    hz.clm_comp contDiffAt_const
  have hlν (ν : ClockBranch) : ContDiffAt ℝ ∞ (lν ν) x := clockWeight_smooth g a x hg hgn ha ν
  have hRν (ν : ClockBranch) : ContDiffAt ℝ ∞ (Rν ν) x := (hlν ν).smul (hAν ν)
  have hEq : tiltedCoeff e ∘ θ = fun y => ∑ ν : ClockBranch, Rν ν y :=
    funext fun y => tiltedCoeff_clock_split e (θ y)
  let W (ν : ClockBranch) := terms 1 β₀ (Rν ν) (gradient Y) x
  let r := m ^ (power α - 3/5)
  let K := (2:ℝ)^N * ((2:ℝ)^N * (Γ*((C*P)*U*T)))
  have hν (ν : ClockBranch) : r * ‖W ν‖ ≤ K :=
    lower_clock_product (lν ν) (Aν ν) Y x α β₀ N m T U (C*P) Γ
      hm hm₁ hT hU (mul_nonneg hC hP) hΓ hα hp hβ₀ hβ₀t (hlν ν) (hAν ν) hY
      (tame_fixed_precomp (operator e ∘ z) (clockMaskCLM ν) x N m T C P hm (hMask ν) hz hAt)
      hYt (hClock ν)
  rw [hEq,lower_terms_finite_sum Finset.univ Rν (gradient Y) x β₀ (fun i _ => hRν i)]
  calc
    r * ‖∑ ν : ClockBranch, W ν‖ ≤ r * ∑ ν : ClockBranch, ‖W ν‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg hm.le _)
    _ ≤ ∑ _ν : ClockBranch, K := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hν i
    _ = _ := by simp [ClockBranch,K]


end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.lower_clock_product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.tilted_lower_clock_bound
