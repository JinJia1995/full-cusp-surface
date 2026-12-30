import MHDFourCusp.TiltedMovingSamples
import MHDFourCusp.TiltedMovingLaws

/-!
# The triangular contact bootstrap through angular order ten

The induction uses only the unit bounds at strictly lower angular
orders. The actual rates cost one power ε⁻¹ per differentiation of
the compact scaled quantities and gain ε^29 at order one.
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

theorem quantitative (i : Family) {k : ℝ} (hk : 0 < k) (B M : ℝ) (big : 1 ≤ B) :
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
    ∀ z : Angles, ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      ‖iteratedFDeriv ℝ j T z‖ ≤ ε^16 ∧
      ‖iteratedFDeriv ℝ j q z‖ ≤ ε^16 ∧
      ‖iteratedFDeriv ℝ j P z‖ ≤ ε^16 := by
  obtain ⟨H,hH,price⟩ := slopes_price i hk B M
  have hB := zero_le_one.trans big
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,price,absorption hB hH]
    with ε he rates absorb
  intro a b τ T q P F J K hτ lo time label inside sf sj sk field gap slant fine good zero
    bend rate close curl pos
  let f := sample ε T q F J K
  have fall (z) : follow T q (fderiv ℝ J) z et < 0 :=
    neg_pos.mp ((mul_pos (clockFactor_pos i) he.1).trans_le (rate z).1)
  have system := triangular hτ lo (time.of_le (by decide)) (label.of_le (by decide))
    inside sj (fun v hv j hj => gap v hv j (hj.trans (by decide))) good zero bend fall
  obtain ⟨dT,dq,dP⟩ := laws he.1 hk fall system curl pos
  intro z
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
  obtain ⟨rt,rq,rp,ht,hq,hp⟩ := rates (f z) size (close z) lower (system z).1
  have small : ε^16 ≤ 1 := pow_le_one₀ he.1.le he.2.le
  intro j
  induction j using Nat.case_strong_induction_on with
  | hz => intro hj; omega
  | hi m ih =>
    intro _ hj
    have hm : m ≤ 9 := by omega
    have m₁ : (m : WithTop ℕ∞) ≤ 10 := by
      exact_mod_cast (show m ≤ 10 by omega)
    have m₂ : (m : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (m : ℕ∞)))
    have t : Jets m 1 z T := by
      refine ⟨(time.of_le m₁).contDiffAt,?_⟩
      intro l hl h
      rw [one_pow]
      exact (ih l h hl (by omega)).1.trans small
    have l : Jets m 1 z q := by
      refine ⟨(label.of_le m₁).contDiffAt,?_⟩
      intro l hl h
      rw [one_pow]
      exact (ih l h hl (by omega)).2.1.trans small
    have obs : Jets m (factor B / ε) z f := sample_jets hm he hτ lo (time.of_le m₁)
      (label.of_le m₁) inside (t.graph l) hB sf sj sk field gap slant fine
    exact ⟨derivative_price obs he.1 (rt.of_le m₂)
      (fun j hj => ht j (hj.trans hm)) dT (absorb m hm),
      derivative_price obs he.1 (rq.of_le m₂)
      (fun j hj => hq j (hj.trans hm)) dq (absorb m hm),
      derivative_price obs he.1 (rp.of_le m₂)
      (fun j hj => hp j (hj.trans hm)) dP (absorb m hm)⟩

#print axioms quantitative
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
