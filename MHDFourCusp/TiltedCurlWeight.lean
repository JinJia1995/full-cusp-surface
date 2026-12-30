import MHDFourCusp.TiltedCurlWord
import MHDFourCusp.TiltedPulledDensity
import MHDFourCusp.RecoveryProductChain

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)
open Commutator (splits)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All restored terms of the actual pulled compatibility word are
controlled by the same physical pointwise energy. The scale s is 1 for
the geometry projection and sqrt(J) for the full weakly measured state. -/
theorem pulled_clock_curl_bound (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m s K Γ : ℝ) (l : Point → ℝ) (P : Q →L[ℝ] E)
    (hm : 0 < m) (hm' : m ≤ 1) (hs : 0 ≤ s) (hK : 0 ≤ K) (hΓ : 0 ≤ Γ)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hclock : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := E) l) x‖ ≤ Γ)
    (hproj : ∀ β : Word, 0 < β.length → β.length ≤ N →
      m ^ power β * (s * ‖P (pulledStateJet q F β x)‖) ≤ K * pulledSize q F N m x) :
    m ^ (power α + 3/10) * (s * ‖lowerClock l α (step none (P ∘ (state q ∘ F))) x‖) ≤
      (2:ℝ)^N * (Γ * (K * pulledSize q F N m x)) := by
  let w := m ^ (power α + 3/10)
  let S := pulledSize q F N m x
  let f := P ∘ (state q ∘ F)
  have hw : 0 ≤ w := (Real.rpow_pos_of_pos hm _).le
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let T := fun a : Word × Word => jet a.1 (clockScalar (F := E) l) x (jet a.2 (step none f) x)
  have hterm (a : Word × Word) (ha : a ∈ splits 1 α) :
      (w * s) * ‖T a‖ ≤ Γ * (K*S) := by
    have hlength := Commutator.order_of_split ha
    obtain ⟨β,γ⟩ := a
    change (β,γ) ∈ splits 1 α at ha
    change 1 ≤ β.length ∧ β.length + γ.length = α.length at hlength
    have hb : 0 < β.length := by omega
    have hn : (none :: γ).length ≤ N := by simp only [List.length_cons]; omega
    have hpower := clock_curl_power ha (List.length_pos_iff.mp hb)
    have hwp : w ≤ m ^ power (none :: γ) := Real.rpow_le_rpow_of_exponent_ge hm hm' hpower
    have hj : jet γ (step none f) x = P (pulledStateJet q F (none :: γ) x) := by
      rw [← jet_cons none γ f]
      exact jet_linear hf P (none :: γ)
    have hdata : w * (s * ‖jet γ (step none f) x‖) ≤ K*S := by
      rw [hj]
      exact (mul_le_mul_of_nonneg_right hwp (mul_nonneg hs (norm_nonneg _))).trans
        (hproj _ (by simp) hn)
    have hT : ‖T (β,γ)‖ ≤ Γ * ‖jet γ (step none f) x‖ :=
      ((jet β (clockScalar (F := E) l) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hclock β hb (by omega)) (norm_nonneg _))
    calc
      _ ≤ (w*s) * (Γ * ‖jet γ (step none f) x‖) :=
        mul_le_mul_of_nonneg_left hT (mul_nonneg hw hs)
      _ = Γ * (w * (s * ‖jet γ (step none f) x‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdata hΓ
  have hsum := sum_le (splits 1 α) T (mul_nonneg hw hs) hterm
  have hc : ((splits 1 α).length:ℝ) ≤ (2:ℝ)^N := by
    exact_mod_cast (splits_length 1 α).trans (Nat.pow_le_pow_right (by decide) hα)
  rw [mul_assoc] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg hΓ (mul_nonneg hK hS)))

/-- Specialize the projection bound to the identity. This is the
sqrt(J)-weighted estimate for the complete, unscaled packed jet.
The clock coefficient bounds are hypotheses on the given cut. -/
theorem pulled_clock_curl_full (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (m Γ : ℝ) (l : Point → ℝ)
    (hm : 0 < m) (hm' : m ≤ 1) (hΓ : 0 ≤ Γ)
    (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hclock : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Q) l) x‖ ≤ Γ) :
    m ^ (power α + 3/10) * (Real.sqrt (q.J (F x)) *
      ‖lowerClock l α (step none (state q ∘ F)) x‖) ≤
        (2:ℝ)^N * (Γ * pulledSize q F N m x) := by
  have hb := pulled_clock_curl_bound q F x α N m (Real.sqrt (q.J (F x))) 1 Γ l
    (ContinuousLinearMap.id ℝ Q) hm hm' (Real.sqrt_nonneg _) zero_le_one hΓ hα hf hclock
    (by
      intro β hβ hN
      rw [one_mul]
      exact (pulled_raw_geometry_and_state q F x hm hJ hJ1 hβ hN).2)
  rw [one_mul] at hb
  exact hb

end MHDFourCusp.MHD.PressureWord.Recovery.Product
