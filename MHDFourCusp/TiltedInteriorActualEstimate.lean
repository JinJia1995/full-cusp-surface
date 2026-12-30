import MHDFourCusp.TiltedInteriorClockProduct

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Eigen)
open scoped ContDiff

abbrev ClockBranch := Option (Option (Fin 2))

def clockMaskCLM : ClockBranch → (Grad Q →L[ℝ] Grad Q)
  | none => ContinuousLinearMap.pi (fun j => if j = none then 0 else ContinuousLinearMap.proj j)
  | some none => ContinuousLinearMap.pi (fun j => if j = none then ContinuousLinearMap.proj none else 0)
  | some (some i) => ContinuousLinearMap.pi
      (fun j => if j = sideIndex i then ContinuousLinearMap.proj none else 0)

def clockWeight (g : ℝ) (a : Fin 2 → ℝ) : ClockBranch → ℝ
  | none => 1
  | some none => g⁻¹
  | some (some i) => -(g⁻¹ * a i)

theorem tiltedCoeff_clock_split (e : Eigen) (p : InterceptParam) :
    tiltedCoeff e p =
      ∑ ν : ClockBranch, clockWeight p.2.1 p.2.2 ν • (operator e p.1).comp (clockMaskCLM ν) := by
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [Fintype.sum_option,Fin.sum_univ_two,clockMaskCLM,clockWeight,tiltedCoeff,physicalTiltedArrayCLM,
    one_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,map_add,map_sub,map_smul,smul_add,
    smul_sub,smul_smul,neg_smul]
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply] <;> abel

theorem clockWeight_smooth (g : Point → ℝ) (a : Point → Fin 2 → ℝ) (x : Point)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) (ν : ClockBranch) :
    ContDiffAt ℝ ∞ (fun y => clockWeight (g y) (a y) ν) x := by
  rcases ν with (_|(_|i))
  · exact contDiffAt_const
  · exact hg.inv hgn
  · exact ((hg.inv hgn).mul (ha i)).neg

theorem jet_finite_sum {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (s : Finset ι) (f : ι → Point → E) (x : Point) (α : Word)
    (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    jet α (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, jet α (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp [jet_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [jet_add (h i (Finset.mem_insert_self _ _))
      (ContDiffAt.sum fun j hj => h j (Finset.mem_insert_of_mem hj))]
    rw [ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem interior_finite_sum {ι E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [DecidableEq ι]
    (s : Finset ι) (A : ι → Point → E →L[ℝ] H)
    (Y : Point → E) (x : Point) (α : Word)
    (hA : ∀ i ∈ s, ContDiffAt ℝ ∞ (A i) x) :
    interior 2 α (fun y => ∑ i ∈ s, A i y) Y x = ∑ i ∈ s, interior 2 α (A i) Y x := by
  induction s using Finset.induction_on with
  | empty => simp [interior,jet_zero,List.map_const,List.sum_replicate]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))]
    simp only [Finset.sum_insert hi,interior,← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro v _
    by_cases he : v.2 = []
    · simp [he]
    · simp only [he,if_false,jet_add (hA i (Finset.mem_insert_self _ _))
        (ContDiffAt.sum fun j hj => hA j (Finset.mem_insert_of_mem hj)),ContinuousLinearMap.add_apply]

theorem tame_fixed_precomp {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : Point → G →L[ℝ] H) (F : E →L[ℝ] G) (x : Point) (N : ℕ) (m T C P : ℝ)
    (hm : 0 < m) (hF : ‖F‖ ≤ P) (hA : ContDiffAt ℝ ∞ A x) (hAt : Tame N m T C A x) :
    Tame N m T (C*P) (fun y => (A y).comp F) x := by
  intro β hβ
  let L := (ContinuousLinearMap.compL ℝ E G H).flip F
  have hh : jet β (fun y => (A y).comp F) x = (jet β A x).comp F :=
    jet_linear hA L β
  rw [hh]
  have hN : ‖(jet β A x).comp F‖ ≤ P * ‖jet β A x‖ :=
    ((ContinuousLinearMap.opNorm_comp_le (jet β A x) F).trans
      (mul_le_mul_of_nonneg_left hF (norm_nonneg _))).trans_eq (mul_comm _ _)
  have hP := (norm_nonneg F).trans hF
  have hb := hAt β hβ
  constructor
  · intro hs
    calc
      _ ≤ m ^ low β * (P * ‖jet β A x‖) := mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hm.le _)
      _ = P * (m ^ low β * ‖jet β A x‖) := by ring
      _ ≤ P*C := mul_le_mul_of_nonneg_left (hb.sup hs) hP
      _ = _ := mul_comm _ _
  · intro hs
    calc
      _ ≤ m ^ power β * (P * ‖jet β A x‖) := mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hm.le _)
      _ = P * (m ^ power β * ‖jet β A x‖) := by ring
      _ ≤ P*(C*T) := mul_le_mul_of_nonneg_left (hb.high hs) hP
      _ = _ := by ring

theorem tilted_interior_clock_bound (e : Eigen)
    (z : Point → Q) (g : Point → ℝ) (a : Point → Fin 2 → ℝ) (Y : Point → Q)
    (x : Point) (α : Word) (N : ℕ) (m T U C P Γ : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U) (hC : 0 ≤ C) (hP : 0 ≤ P) (hΓ : 0 ≤ Γ)
    (hα : α.length ≤ N) (hp : 1 ≤ power α)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x)
    (hz : ContDiffAt ℝ ∞ (operator e ∘ z) x) (hY : ContDiffAt ℝ ∞ Y x)
    (hAt : Tame N m T C (operator e ∘ z) x) (hYt : Tame N m T U Y x)
    (hMask : ∀ ν, ‖clockMaskCLM ν‖ ≤ P)
    (hClock : ∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) :
    let θ : Point → InterceptParam := fun y => (z y,g y,a y)
    m ^ (power α - 3/5) * ‖interior 2 α (tiltedCoeff e ∘ θ) (gradient Y) x‖ ≤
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
  let W (ν : ClockBranch) := interior 2 α (Rν ν) (gradient Y) x
  let r := m ^ (power α - 3/5)
  let K := (2:ℝ)^N * ((2:ℝ)^N * (Γ*((C*P)*U*T)))
  have hν (ν : ClockBranch) : r * ‖W ν‖ ≤ K :=
    interior_clock_product (lν ν) (Aν ν) Y x α N m T U (C*P) Γ
      hm hm₁ hT hU (mul_nonneg hC hP) hΓ hα hp (hlν ν) (hAν ν) hY
      (tame_fixed_precomp (operator e ∘ z) (clockMaskCLM ν) x N m T C P hm (hMask ν) hz hAt)
      hYt (hClock ν)
  rw [hEq,interior_finite_sum Finset.univ Rν (gradient Y) x α (fun i _ => hRν i)]
  calc
    r * ‖∑ ν : ClockBranch, W ν‖ ≤ r * ∑ ν : ClockBranch, ‖W ν‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg hm.le _)
    _ ≤ ∑ _ν : ClockBranch, K := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hν i
    _ = _ := by simp [ClockBranch,K]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.tiltedCoeff_clock_split
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.interior_finite_sum

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.tilted_interior_clock_bound
