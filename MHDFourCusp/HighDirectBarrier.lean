import MHDFourCusp.HighRateBarrier

/-!
# Continuity and improvement of the direct energy on a regular tube

The closed bound at twice the initial budget is used for the first
contact argument. After excluding contact we apply the improvement
at each time to recover the original budget.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box)

variable {b : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {r E D c ε M : ℝ} {n : ℕ}

theorem direct_cont (h : Top.Tube b f v rest r E D c) (n : ℕ) :
    ContinuousOn (Hierarchy.direct b f n) (Icc b.start b.stop) :=
  Hierarchy.weighted_cont h (S := Hierarchy.positive n)
    (E := fun α => b.mass (Hierarchy.raw f n α))
    (fun α => (Hierarchy.raw_joint h n α).mass_cont)

theorem direct_barrier (h : Top.Tube b f v rest r E D c) (hM : 0 < M)
    (h₀ : ε^2 * Hierarchy.direct b f n b.start ≤ M)
    (improve : ∀ t ∈ Icc b.start b.stop,
      (∀ s ∈ Icc b.start t, ε^2 * Hierarchy.direct b f n s ≤ 2*M) →
      ε^2 * Hierarchy.direct b f n t ≤ M) :
    ∀ s ∈ Icc b.start b.stop, ε^2 * Hierarchy.direct b f n s ≤ M := by
  let F := fun s : ℝ => ε^2 * Hierarchy.direct b f n s
  have hc : ContinuousOn F (Icc b.start b.stop) := continuousOn_const.mul (direct_cont h n)
  have hj : M < 2*M := by linarith only [hM]
  have hh := Compression.first_contact (F := fun s (_ : Unit) => F s)
    (U := Iio (2*M)) (K := Iic (2*M))
    (hc.comp continuous_fst.continuousOn (fun _ hx => hx.1))
    isOpen_Iio isClosed_Iic Iio_subset_Iic_self
    (fun _ => h₀.trans_lt hj)
    (fun t ht hw _ => (improve t ht (fun s hs => hw s hs ())).trans_lt hj)
  intro s hs
  exact improve s hs fun t ht => (show F t < 2*M from hh t ⟨ht.1,ht.2.trans hs.2⟩ ()).le

end MHDFourCusp.Terminal.EntranceCell
end
