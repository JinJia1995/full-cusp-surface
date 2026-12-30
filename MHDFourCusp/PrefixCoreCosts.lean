import MHDFourCusp.LowerMatrixRegular

/-! The row norm is priced before the required size of the derivative
of the multiplier is prescribed. In particular do not choose a new
metric after computing the central threshold. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp MHD MHD.PressureWord MHD.PressureWord.LowerMatrix
open ClockVariation
open scoped ContDiff

structure PrefixCoreCosts (i : Family) (κ R D D₂ A : ℝ) where
  S : ℝ
  M : ℝ
  H : ℝ
  G : ℝ
  L : ℝ
  drift : Drift (fixedSelection i).e (rangeSet κ (R+1)) (max D (A+1)) D₂ S
  test : StripNorm.UniformTest (symbols (fixedSelection i).e) Top.form (rangeSet κ (R+1)) M H
  cross : Separation (fixedSelection i).e (rangeSet κ (R+1)) G
  coeff : UniformFirst (fixedSelection i).e (rangeSet κ (R+1)) (max D (A+1)) S L

theorem prefix_core_costs {i : Family} {κ H : ℝ} (hr : LowRadius i κ H)
    (R D D₂ A : ℝ) : Nonempty (PrefixCoreCosts i κ R D D₂ A) := by
  obtain ⟨s,hu,_⟩ := hr.toRadius.region (zero_lt_one : 0 < (1:ℝ)) (R+1)
  have he : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  rw [he] at s
  obtain ⟨S,hh⟩ := drift s hu (max D (A+1)) D₂
  obtain ⟨M,H',hg⟩ := StripNorm.uniform_test (S := Top.form) s
    (fun z hz => (Top.form_smooth (hu z hz)).continuousAt.continuousWithinAt)
    (fun z hz => metric_pos (hu z hz)) (fun z _ => metric_comm z.1)
  obtain ⟨G,hG⟩ := separation s
  obtain ⟨L,hL⟩ := uniform_first s hu (max D (A+1)) S
  exact ⟨⟨S,M,H',G,L,hh,hg,hG,hL⟩⟩

namespace PrefixCoreCosts
variable {i : Family} {κ R D D₂ A : ℝ}
variable (b : PrefixCoreCosts i κ R D D₂ A)

theorem atThreshold (Λ : ℝ) :
    ∃ k : PrefixCosts i κ R D D₂ A Λ,
      k.S = b.S ∧ k.M = b.M ∧ k.H = b.H ∧ k.G = b.G ∧ k.L = b.L := by
  obtain ⟨ν₀,Δ,hp⟩ := plan b.G Λ b.coeff.large b.test.metric (fraction_pos i)
  exact ⟨⟨b.S,b.M,b.H,b.G,b.L,ν₀,Δ,b.drift,b.test,b.cross,b.coeff,hp⟩,
    rfl,rfl,rfl,rfl,rfl⟩

end PrefixCoreCosts
end MHDFourCusp.Terminal.EntranceCell
