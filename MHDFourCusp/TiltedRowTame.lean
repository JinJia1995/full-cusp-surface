import MHDFourCusp.TiltedRowProducts
import MHDFourCusp.TiltedInteriorStateTame

/-!
# Uniform estimate before the final normal matrix

After rescaling the state, the forcing carries two amplitude factors
and each differentiated input carries one. Keep the explicit clock
derivatives outside the composition estimate. This makes the constant
independent of the spacing and of the amplitude.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Eigen)
open scoped ContDiff

theorem row_clock_bound (e : Eigen)
    (z : Point → Q) (g : Point → ℝ) (a : Point → Fin 2 → ℝ) (Y : Point → Q)
    (x : Point) (α : Word) (N : ℕ) (m T U C P Γ : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U) (hC : 0 ≤ C) (hP : 0 ≤ P) (hΓ : 0 ≤ Γ)
    (hα : α.length ≤ N)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x)
    (hz : ContDiffAt ℝ ∞ (operator e ∘ z) x) (hY : ContDiffAt ℝ ∞ Y x)
    (hAt : Tame N m T C (operator e ∘ z) x) (hYt : Tame N m T U Y x)
    (hMask : ∀ ν, ‖clockMaskCLM ν‖ ≤ P)
    (hClock : ∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) :
    let θ : Point → InterceptParam := fun y => (z y,g y,a y)
    m ^ power α * ‖terms 2 α (tiltedCoeff e ∘ θ) (gradient Y) x‖ ≤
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
  let W (ν : ClockBranch) := terms 2 α (Rν ν) (gradient Y) x
  let r := m ^ power α
  let K := (2:ℝ)^N * ((2:ℝ)^N * (Γ*((C*P)*U*T)))
  have hν (ν : ClockBranch) : r * ‖W ν‖ ≤ K :=
    row_clock_product (lν ν) (Aν ν) Y x α N m T U (C*P) Γ
      hm hm₁ hT hU (mul_nonneg hC hP) hΓ hα (hlν ν) (hAν ν) hY
      (tame_fixed_precomp (operator e ∘ z) (clockMaskCLM ν) x N m T C P hm (hMask ν) hz hAt)
      hYt (hClock ν)
  rw [hEq,row_terms_finite_sum Finset.univ Rν (gradient Y) x α (fun i _ => hRν i)]
  calc
    r * ‖∑ ν : ClockBranch, W ν‖ ≤ r * ∑ ν : ClockBranch, ‖W ν‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg hm.le _)
    _ ≤ ∑ _ν : ClockBranch, K := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hν i
    _ = _ := by simp [ClockBranch,K]


def rowSource (α : Word) (A : Point → Grad Q →L[ℝ] Rows)
    (Y : Point → Q) (x : Point) (R : Rows) : Rows :=
  R - terms 2 α A (gradient Y) x - rowSingles α A Y x

def normalizedSource (e : Eigen) (N₀ : Point → Q) (g : Point → ℝ)
    (a : Point → Fin 2 → ℝ) (x : Point) (α : Word) (ε : ℝ) : Rows :=
  let θ : Point → InterceptParam := fun y => (N₀ y, g y, a y)
  rowSource α (tiltedCoeff e ∘ θ) (fun y => ε • N₀ y) x
    ((ε*ε) • jet α (forcing e ∘ N₀) x)

/-- Simultaneous composition constants for a fixed compact set
of normalized states and a fixed bound on lower derivatives. -/
structure RowComposition (e : Eigen) (N : ℕ) (K : Set Q) (U CF CO : ℝ) : Prop where
  force_nonneg : 0 ≤ CF
  op_nonneg : 0 ≤ CO
  force : Composition N N K U CF (forcing e)
  op : Composition N N K U CO (operator e)

theorem row_composition (e : Eigen) (N : ℕ) {K : Set Q} {U : ℝ}
    (hK : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z) (hU : 0 ≤ U) :
    ∃ CF CO, RowComposition e N K U CF CO := by
  obtain ⟨CF,hF,hF'⟩ := composition N N hK hU
    (f := forcing e) (fun z hz => forcing_smooth (hr z hz))
  obtain ⟨CO,hO,hO'⟩ := composition N N hK hU
    (f := operator e) (fun z hz => op_smooth (hr z hz))
  exact ⟨CF,CO,hF,hO,hF',hO'⟩

def rowSourceCost (N : ℕ) (U CF CO P Γ L B : ℝ) : ℝ :=
  CF + 4 * ((2:ℝ)^N * ((2:ℝ)^N * (Γ*((CO*P)*U)))) + N * ((L*B)*U)

theorem row_step_bound (e : Eigen) (θ : Point → InterceptParam)
    (x : Point) (i : Index) {L B : ℝ}
    (hr : (symbols e).RegularAt (θ x).1) (hg : (θ x).2.1 ≠ 0)
    (hθ : ContDiffAt ℝ ∞ θ x)
    (hL : ‖fderiv ℝ (tiltedCoeff e) (θ x)‖ ≤ L) (hB : ‖step i θ x‖ ≤ B) :
    ‖step i (tiltedCoeff e ∘ θ) x‖ ≤ L*B := by
  have h := (tiltedCoeff_smooth e (θ x) hr hg).differentiableAt (by simp)
  have h₁ : step i (tiltedCoeff e ∘ θ) x = fderiv ℝ (tiltedCoeff e) (θ x) (step i θ x) := by
    change fderiv ℝ (tiltedCoeff e ∘ θ) x (Cartesian.e i) = _
    rw [fderiv_comp x h (hθ.differentiableAt (by simp))]
    rfl
  rw [h₁]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hL hB (norm_nonneg _) ((norm_nonneg (fderiv ℝ (tiltedCoeff e) (θ x))).trans hL))

theorem row_source_bound (e : Eigen) (z : Point → Q) (g : Point → ℝ)
    (a : Point → Fin 2 → ℝ) (x : Point) (α : Word) (N : ℕ)
    {m T ε U CF CO P Γ L B : ℝ} {K : Set Q}
    (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hU : 0 ≤ U) (hP : 0 ≤ P) (hΓ : 0 ≤ Γ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hα₀ : 0 < α.length) (hα : α.length ≤ N)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x)
    (hz : ContDiffAt ℝ ∞ z x) (hr : (symbols e).RegularAt (z x))
    (hK : z x ∈ K) (hc : RowComposition e N K U CF CO) (hzT : Tame N m T U z x)
    (hMask : ∀ ν, ‖clockMaskCLM ν‖ ≤ P)
    (hClock : ∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) :
    let θ : Point → InterceptParam := fun y => (z y, g y, a y)
    ‖fderiv ℝ (tiltedCoeff e) (θ x)‖ ≤ L →
    (∀ i ∈ α, ‖step i θ x‖ ≤ B) →
    m ^ power α * ‖normalizedSource e z g a x α ε‖ ≤
      rowSourceCost N U CF CO P Γ L B * (ε*T) := by
  intro θ hL' hB'
  let A := tiltedCoeff e ∘ θ
  let Y := fun y => ε • z y
  let R := jet α (forcing e ∘ z) x
  let u := m ^ power α
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hθ : ContDiffAt ℝ ∞ θ x := hz.prodMk (hg.prodMk (contDiffAt_pi.mpr ha))
  have hAt : Tame N m T CO (operator e ∘ z) x :=
    fun β hβ => hc.op hm hm₁ hT hz hK hzT β hβ hβ
  have hYt := tame_const_scale z x N m T U ε hm he hz hzT
  have hY : ContDiffAt ℝ ∞ Y x := contDiffAt_const.smul hz
  have hForce : u * ‖(ε*ε) • R‖ ≤ CF * (ε*T) := by
    have hR : u * ‖R‖ ≤ CF*T := (hc.force hm hm₁ hT hz hK hzT α hα hα).high hα₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg he he), mul_left_comm]
    exact (mul_le_mul (mul_le_of_le_one_right he he₁) hR (by positivity) he).trans_eq (by ring)
  have hClock' := row_clock_bound e z g a Y x α N m T (ε*U) CO P Γ
    hm hm₁ hT (mul_nonneg he hU) hc.op_nonneg hP hΓ hα hg hgn ha
    ((op_smooth hr).comp x hz) hY hAt hYt hMask hClock
  have hSing := row_singles_bound A Y x α hm hm₁ hT (mul_nonneg he hU)
    (mul_nonneg hL hB) hα hY hYt
    (fun i hi => row_step_bound e θ x i hr hgn hθ hL' (hB' i hi))
  have hN : (α.length : ℝ) ≤ N := by exact_mod_cast hα
  have hSing' := hSing.trans (mul_le_mul_of_nonneg_right hN (by positivity))
  let P₂ := terms 2 α A (gradient Y) x
  let P₁ := rowSingles α A Y x
  calc
    u * ‖(ε*ε) • R - P₂ - P₁‖ ≤ u * (‖(ε*ε) • R‖ + ‖P₂‖ + ‖P₁‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) hu
    _ ≤ CF * (ε*T) + 4 * ((2:ℝ)^N * ((2:ℝ)^N * (Γ*((CO*P)*(ε*U)*T)))) +
        N * ((L*B)*((ε*U)*T)) := by
      rw [mul_add,mul_add]
      exact add_le_add (add_le_add hForce hClock') hSing'
    _ = _ := by unfold rowSourceCost; ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.row_composition
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.row_source_bound
