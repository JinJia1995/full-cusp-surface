import MHDFourCusp.TiltedMovingShort

/-!
# Uniform eleventh derivatives of both physical contact graphs

The tenth derivative of each physical slope is evaluated along
the C^10 label curve. The label equation itself is differentiated
only nine times. In particular there is no need for a thirteenth
interior derivative or a twelfth small derivative of the slant.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 7900
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et ea)
open Collar (fixedEigen)
open scoped ContDiff

theorem extra_order (i : Family) {k : ℝ} (hk : 0 < k) (B M : ℝ) (big : 1 ≤ B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {a b τ : ℝ} {T q P : Angles → ℝ}
      {F : X → Q} {J : X → ℝ} {K : X → Angles},
    0 < τ → (∀ y, τ < T y) → ContDiff ℝ 10 T → ContDiff ℝ 10 q →
    (∀ y, q y ∈ Ioo a b) →
    (∀ v ∈ below T a b, ContDiffAt ℝ ∞ F v) →
    (∀ v ∈ below T a b, ContDiffAt ℝ ∞ J v) →
    (∀ v ∈ below T a b, ContDiffAt ℝ ∞ K v) →
    (∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j F v‖ ≤ B) →
    (∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j J v‖ ≤ B) →
    (∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j K v‖ ≤ B) →
    (∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 11 → ‖iteratedFDeriv ℝ j K v‖ ≤ B*ε^50) →
    (∀ x ∈ slab a b, 0 ≤ terminal T J x) →
    (∀ z, terminal T J (z,q z) = 0) →
    (∀ z, k ≤ fderiv ℝ (normal (terminal T (fderiv ℝ J))) (z,q z) (0,1)) →
    (∀ z, clockFactor i*ε ≤ -follow T q (fderiv ℝ J) z et ∧
           -follow T q (fderiv ℝ J) z et ≤ B*ε) →
    (∀ z, dist (pressureArgs (follow T q F z)) (MHD.rest,0) ≤ ε^5+M*ε) →
    (∀ z e : Angles,
      follow T q (fderiv ℝ J) z (angle_in e) = rowAt e (follow T q (fderiv ℝ K) z ea) ∧
      follow T q (fderiv ℝ (fderiv ℝ J)) z (angle_in e) ea =
        rowAt e (follow T q (fderiv ℝ (fderiv ℝ K)) z ea ea)) →
    (∀ z e : Angles, fderiv ℝ P z e =
      (fixedEigen i).speed (pressureArgs (follow T q F z)) * fderiv ℝ T z e +
        rowAt e (follow T q K z)) →
    Differentiable ℝ P →
    ContDiff ℝ 11 P ∧
    (∀ z, ‖iteratedFDeriv ℝ 11 T z‖ ≤ ε^16 ∧ ‖iteratedFDeriv ℝ 11 P z‖ ≤ ε^16) ∧
    ∀ z : Angles, ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      ‖iteratedFDeriv ℝ j T z‖ ≤ ε^16 ∧
      ‖iteratedFDeriv ℝ j q z‖ ≤ ε^16 ∧
      ‖iteratedFDeriv ℝ j P z‖ ≤ ε^16 := by
  obtain ⟨H,_,price⟩ := short_price i B M big
  have hB := zero_le_one.trans big
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,price,absorb_ten (10*B) H,
    quantitative i hk B M big] with ε he rates absorb ten
  intro a b τ T q P F J K hτ lo time label inside sf sj sk field gap slant fine good zero
    bend rate close curl pos diff
  have lower_orders := ten hτ lo time label inside sf sj sk field gap slant fine good zero
    bend rate close curl pos
  let f := sample ε T q F J K
  have fall (z) : follow T q (fderiv ℝ J) z et < 0 :=
    neg_pos.mp ((mul_pos (clockFactor_pos i) he.1).trans_le (rate z).1)
  have system := triangular hτ lo (time.of_le (by decide)) (label.of_le (by decide))
    inside sj (fun v hv j hj => gap v hv j (hj.trans (by decide))) good zero bend fall
  obtain ⟨dT,_,dP⟩ := laws he.1 hk fall system curl pos
  let g := fun z => short (f z)
  have eqT : fderiv ℝ T = fun z => ε^29 • timeSlope (g z) := dT
  have eqP : fderiv ℝ P = fun z => ε^29 • placeSlope i (g z) := dP
  have strong (z : Angles) : ContDiffAt ℝ 10 (fderiv ℝ P) z ∧
      ‖iteratedFDeriv ℝ 11 T z‖ ≤ ε^16 ∧ ‖iteratedFDeriv ℝ 11 P z‖ ≤ ε^16 := by
    have top : |follow T q (fderiv ℝ J) z et| ≤ B*ε := by
      rw [abs_of_neg (fall z)]
      exact (rate z).2
    have size : ‖f z‖ ≤ B := sample_size he hτ lo inside big sf sj sk
      (fun v hv j hj => field v hv j (hj.trans (by decide)))
      (fun v hv j hj => gap v hv j (hj.trans (by decide)))
      (fun v hv j hj => fine v hv j (hj.trans (by decide))) z top
    have lower : clockFactor i ≤ -(f z).2.2.1.1 := by
      change clockFactor i ≤ -(ε⁻¹ * follow T q (fderiv ℝ J) z et)
      rw [← mul_neg,le_inv_mul_iff₀ he.1,mul_comm ε]
      exact (rate z).1
    obtain ⟨rt,rp,ht,hp⟩ := rates (f z) size (close z) lower
    have small : ε^16 ≤ 1 := pow_le_one₀ he.1.le he.2.le
    have t : Jets 10 1 z T := by
      refine ⟨time.contDiffAt,?_⟩
      intro l hl h
      rw [one_pow]
      exact (lower_orders z l hl h).1.trans small
    have l : Jets 10 1 z q := by
      refine ⟨label.contDiffAt,?_⟩
      intro l hl h
      rw [one_pow]
      exact (lower_orders z l hl h).2.1.trans small
    have obs : Jets 10 (factor (10*B)/ε) z g := short_jets he hτ lo time label inside
      (t.graph l) hB sf sj sk field gap slant fine
    have m : ((10:ℕ) : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (le_top (a := (10:ℕ∞)))
    have r : ContDiffAt ℝ 10 (placeSlope i ∘ g) z := (rp.of_le m).comp z obs.1
    refine ⟨?_,derivative_price obs he.1 (rt.of_le m) ht eqT absorb,
      derivative_price obs he.1 (rp.of_le m) hp eqP absorb⟩
    rw [eqP]
    exact r.const_smul (ε^29)
  refine ⟨?_,fun z => (strong z).2,lower_orders⟩
  change ContDiff ℝ (10+1) P
  rw [contDiff_succ_iff_fderiv]
  exact ⟨diff,by simp,contDiff_iff_contDiffAt.mpr fun z => (strong z).1⟩

#print axioms extra_order
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
