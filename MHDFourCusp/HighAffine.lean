import MHDFourCusp.HighAffineBounds
import MHDFourCusp.HighLift

/-!
# The incoming graph comparison in the original pressure variables

At each fixed order we take the family of all admissible samples at
once, allowing the amplitude to vary. This chooses one constant before
the amplitude, the sample and the derivative word. In particular the
relative spacing estimate uses the spacing at the reference label,
even when this spacing is close to zero.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology
open MHD MHD.PressureWord
open Regional (planeProj)

variable {i : Family} {ρ L B C : ℝ} {n : ℕ} {c : Sample i ρ L B}

theorem JetDifference.relative (h : JetDifference c n C)
    (α : Word) (hα : α.length ≤ n) :
    |(jet α (state c.f) c.target).2.1.1 -
      (jet α (planeState c.w ∘ planeProj) c.p).2.1.1| ≤ c.J c.p * (C * c.ε^113) := by
  have hs := (norm_snd_le _).trans (h.weighted α hα)
  have hj := (norm_fst_le _).trans ((norm_fst_le _).trans hs)
  change ‖(c.J c.p)⁻¹ * ((jet α (state c.f) c.target).2.1.1 -
    (jet α (planeState c.w ∘ planeProj) c.p).2.1.1)‖ ≤ _ at hj
  rwa [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr c.J_pos),
    inv_mul_le_iff₀ c.J_pos] at hj

theorem JetDifference.spacing (h : JetDifference c n C) :
    |c.f.J c.target - c.J c.p| ≤ c.J c.p * (C * c.ε^113) :=
  h.relative [] (Nat.zero_le _)

theorem JetDifference.weak (h : JetDifference c n C)
    (α : Word) (hα : α.length ≤ n) :
    ‖(jet α (state c.f) c.target).2.2 -
      (jet α (planeState c.w ∘ planeProj) c.p).2.2‖ ≤
      c.ε / c.J c.p * (C * c.ε^113) := by
  have hw := (norm_snd_le _).trans ((norm_snd_le _).trans (h.weighted α hα))
  change ‖(c.J c.p / c.ε) • ((jet α (state c.f) c.target).2.2 -
    (jet α (planeState c.w ∘ planeProj) c.p).2.2)‖ ≤ _ at hw
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos c.J_pos c.pos),
    ← inv_div,inv_mul_le_iff₀ (div_pos c.pos c.J_pos)] at hw

/-- Comparison of all pressure words through order n, and the positions
through order n+1. The two centers represent the same physical point. -/
theorem graph_difference (i : Family) (n : ℕ) (ρ L B r₀ : ℝ) (hr : 0 < r₀) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ c : Sample i ρ L B,
      c.ε = ε → c.r = r₀ → n+4 ≤ c.N → 320+206*n ≤ c.q → JetDifference c n C := by
  obtain ⟨S,hS,hgraph⟩ := graph_jet i n ρ L B r₀ hr
  let I := {c : Sample i ρ L B // c.ε ∈ S ∧ c.r = r₀ ∧ n+4 ≤ c.N ∧ 320+206*n ≤ c.q}
  let f : I → Sample i ρ L B := Subtype.val
  obtain ⟨hu,hΦ⟩ := hgraph f (fun k => k.property.1) (fun k => k.property.2.1)
    (fun k => k.property.2.2.1) (fun k => k.property.2.2.2)
  obtain ⟨C,hC,h⟩ := undo_comparison f hu hΦ
  refine ⟨C,hC,?_⟩
  filter_upwards [hS] with ε hε c hc hd hN hq
  exact h ⟨c,by rw [hc]; exact hε,hd,hN,hq⟩

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
