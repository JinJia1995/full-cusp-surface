import MHDFourCusp.PressureThreeGain
import MHDFourCusp.PressureClosingCombined
import MHDFourCusp.HighTrial

/-! The endpoint increase follows from the three-clock estimate with
an explicitly retained edge price, not a single worse spacing power. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord
open PressureRows (Chart)
open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (μ)
open Hierarchy (energy augmented damping)
open Closing (combinedPotential)

theorem Increase.of_three_gain {b : Box} {f : PressureRows.Chart} {cut : ℝ → ℝ} {u : State}
    {r R D c₀ ν δ c L ε A c₁ G₉ G₄ G₁ Λ V K₉ K₄ K₁ K_e W : ℝ} {N : ℕ}
    (h : MHD.PressureWord.Top.Tube b f cut u r R D c₀) (a : Bounds b f cut ν δ c L)
    (hv : ContDiff ℝ 1 cut) (scale : ShortStrip.Scale (μ b f) b.start c₀ A c₁ ε)
    (h₉ : 0 ≤ K₉) (h₄ : 0 ≤ K₄) (h₁ : 0 ≤ K₁) (h_e : 0 ≤ K_e) (hΛ : 0 ≤ Λ)
    (p₉ : G₉ ≤ K₉/ε^3) (p₄ : G₄ ≤ K₄/ε^6) (p₁ : G₁ ≤ K₁/ε^7)
    (p_e : Λ ≤ K_e/ε^8) (duration : b.stop-b.start ≤ 2*ε^50)
    (hinit : augmented b f cut ν N b.start ≤ V)
    (small : (Real.exp (ShortStrip.threeGain A c₁ K₉ K₄ K₁ ε)-1)*V +
      Real.exp (ShortStrip.threeGain A c₁ K₉ K₄ K₁ ε)*(2*K_e*ε^42) ≤ W)
    (est : augmented b f cut ν N b.stop +
      (∫ s in b.start..b.stop, 1/2 * damping b f cut ν c c₀ N s) ≤
      Real.exp (combinedPotential G₉ G₄ G₁ c₀ (μ b f b.start)) *
        (augmented b f cut ν N b.start + Λ*(b.stop-b.start))) :
    Increase b f N W := by
  let P := ShortStrip.threeGain A c₁ K₉ K₄ K₁ ε
  have he := scale.pos
  have hP : 0 ≤ P := by
    unfold P ShortStrip.threeGain ShortStrip.price
    have hA := scale.upper
    have hc := scale.speed
    positivity
  have hs : b.start ∈ Icc b.start b.stop := left_mem_Icc.mpr b.time
  have hstart : 0 ≤ augmented b f cut ν N b.start :=
    add_nonneg (Hierarchy.vol_pos b hs) (Hierarchy.nonneg h a N hs).1
  have hp : combinedPotential G₉ G₄ G₁ c₀ (μ b f b.start) ≤ P :=
    ShortStrip.three_gain_bound scale (h.clock.pos _ hs).le h₉ h₄ h₁ p₉ p₄ p₁
  have hedge : Λ*(b.stop-b.start) ≤ 2*K_e*ε^42 := calc
    _ ≤ (K_e/ε^8)*(2*ε^50) :=
      mul_le_mul p_e duration (sub_nonneg.mpr b.time)
        (div_nonneg h_e (pow_nonneg he.le _))
    _ = _ := by field_simp [he.ne']; ring
  have hI : 0 ≤ (∫ s in b.start..b.stop, 1/2 * damping b f cut ν c c₀ N s) :=
    intervalIntegral.integral_nonneg b.time (fun s hs =>
      mul_nonneg (by norm_num) (Hierarchy.nonneg h a N hs).2)
  have hm : augmented b f cut ν N b.stop ≤
      Real.exp P * (augmented b f cut ν N b.start + Λ*(b.stop-b.start)) :=
    ((le_add_of_nonneg_right hI).trans est).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hp)
        (add_nonneg hstart (mul_nonneg hΛ (sub_nonneg.mpr b.time))))
  have hf := mul_le_mul_of_nonneg_left hedge (Real.exp_pos P).le
  have hg := mul_le_mul_of_nonneg_left hinit (sub_nonneg.mpr (Real.one_le_exp hP))
  have hinc : augmented b f cut ν N b.stop ≤ augmented b f cut ν N b.start + W := by
    exact (hm.trans (by linarith only [hf,hg,small]))
  refine ⟨cut,ν,δ,c,L,hv,a,?_⟩
  unfold augmented at hinc
  have hvconst : Hierarchy.vol b b.stop = Hierarchy.vol b b.start := rfl
  linarith only [hinc,hvconst]

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.Increase.of_three_gain
