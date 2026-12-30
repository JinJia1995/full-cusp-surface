import MHDFourCusp.SmallFactor

/-!
# Integrated estimates starting at the actual entrance

In the hierarchy the remainder can have either sign. Only the initial
energy is multiplied by an upper bound, and its source integral keeps
the exact positive weight. In the top estimate the source is nonnegative,
so the same constant can multiply both terms.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord
open MHD.PressureWord.Top (μ)

variable {ε R ρ L δ κ : ℝ} {q : ℕ} {τ a x : Family → ℝ}
  {U : PlaneRays.Profile} {i : Family}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {E A H M K G Y Z D₁ Λ : ℝ} {n n₀ : ℕ} {B : Box}

open SmallFactor

namespace SmallFactor

def squareFactor (B : Box) (f : PressureRows.Chart) (n : ℕ) (c t : ℝ) :=
  Real.exp (Time.potential (4/5) (2 + Top.multiplier n c) c (μ B f t))

private theorem multiplier_le (he : ε ≤ 1) (i : Family) (n : ℕ) :
    Top.multiplier n (fraction i * ε) ≤ Top.multiplier n (fraction i) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (fraction_pos i).le he) (by norm_num)) (Nat.cast_nonneg _)

end SmallFactor

namespace Incoming
variable (h : Incoming q ρ δ L κ M K H A G Y Z n₀ B u w)
include h

theorem hierarchy_growth (hs : Admissible i ρ L G n ε) :
    Growth B (Hierarchy.factor B (chart u w ρ) n (fraction i * ε) G)
      (lowerCost i (9/10)) (hierarchyCost i ρ L G n) ε (41/10) := by
  apply growth h.clock (by norm_num : (9:ℝ)/10 < 1) (by norm_num) _ _ hs.error hs.high
  · exact (le_add_of_nonneg_right (h.energy.top.multiplier_nonneg n)).trans
      (le_add_of_nonneg_right (Hierarchy.expense_nonneg h.energy.top h.energy.low n))
  · exact add_le_add (add_le_add le_rfl (multiplier_le hs.small i n)) le_rfl

theorem square_growth (hs : Admissible i ρ L G n ε) :
    Growth B (squareFactor B (chart u w ρ) n (fraction i * ε))
      (lowerCost i (4/5)) (topCost i ρ L n) ε (46/5) :=
  growth h.clock (by norm_num : (4:ℝ)/5 < 1) (by norm_num)
    (le_add_of_nonneg_right (h.energy.top.multiplier_nonneg n))
    (add_le_add le_rfl (multiplier_le hs.small i n)) hs.error hs.top

/-- The interval may stop at any regular time in the cell. -/
theorem signed_prefix (hn : n₀ ≤ n) {t : ℝ} (ht : t ∈ Icc B.start B.stop) :
    let f := chart u w ρ
    let c := fraction i * ε
    let J := Hierarchy.factor B f n c G
    let E := Hierarchy.energy B f id (test δ) n
    E t + (∫ s in B.start..t, Hierarchy.damping B f id (test δ) c c n s) ≤
      J B.start * E B.start +
        ∫ s in B.start..t, J s *
          Hierarchy.remainder B f id (test δ) c H (stateBound i ρ L κ M) n s := by
  have hT := h.energy.top
  have ha := h.energy.low
  have hi := Icc_subset_Icc_right (a := B.start) ht.2
  refine Top.integrate_factor (ShortStrip.restrict hT.clock ht)
    (Hierarchy.rate_pos hT ha n) (by norm_num : (9:ℝ)/10 < 1)
    ((Hierarchy.energy_cont hT (test δ) n).mono hi)
    ((Hierarchy.damping_cont hT (test δ) (fraction i * ε) n).mono hi)
    ((Hierarchy.remainder_cont hT (test δ) H n).mono hi)
    (fun _ hx => (Hierarchy.nonneg hT ha n (hi hx)).1)
    (fun _ hx => (Hierarchy.nonneg hT ha n (hi hx)).2) ?_
  intro s hx
  rw [← neg_div]
  exact (h.orders n hn).derivative s ⟨hx.1,hx.2.trans_le ht.2⟩

theorem signed_small (hs : Admissible i ρ L G n ε) (hn : n₀ ≤ n) :
    let f := chart u w ρ
    let c := fraction i * ε
    Hierarchy.budget B f id (test δ) c c n ≤
      (1 + hierarchyCost i ρ L G n * ε ^ ((41:ℝ)/10)) *
        Hierarchy.energy B f id (test δ) n B.start +
      ∫ s in B.start..B.stop, Hierarchy.factor B f n c G s *
        Hierarchy.remainder B f id (test δ) c H (stateBound i ρ L κ M) n s :=
  (h.signed_prefix hn (right_mem_Icc.mpr B.time)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (h.hierarchy_growth hs).last
      (Hierarchy.nonneg h.energy.top h.energy.low n (left_mem_Icc.mpr B.time)).1) le_rfl)

end Incoming

namespace FixedCell
variable (h : FixedCell q ρ δ L κ M K H A G Y Z D₁ Λ n₀ B u w)
include h

theorem squares_prefix (o : FixedOrder i κ E D₁ Λ n₀) (hH : 0 < H)
    (hs : Admissible i ρ L G n ε) (hn : n₀ ≤ n)
    {t : ℝ} (ht : t ∈ Icc B.start B.stop) :
    let f := chart u w ρ
    let c := fraction i * ε
    Top.total B f n t + (∫ s in B.start..t, Top.damping B f n c s) ≤
      (1 + topCost i ρ L n * ε ^ ((46:ℝ)/5)) * (Top.total B f n B.start +
        ∫ s in B.start..t, Top.forcingCost B f n c H (stateBound i ρ L κ M) s) := by
  let f := chart u w ρ
  let c := fraction i * ε
  let J := 2 + Top.multiplier n c
  let P := fun s => Time.potential ((4:ℝ)/5) J c (μ B f s)
  let R₁ := 1 + topCost i ρ L n * ε ^ ((46:ℝ)/5)
  have hT := h.energy.top
  have hp : (4:ℝ)/5 < 1 := by norm_num
  have hk : 0 ≤ J := add_nonneg zero_le_two (hT.multiplier_nonneg n)
  have hi := Icc_subset_Icc_right (a := B.start) ht.2
  have hf := (hT.forcing_cont n H).mono hi
  have hw := Top.integrate_factor (ShortStrip.restrict hT.clock ht) hk hp
    ((hT.total_cont n).mono hi) ((hT.damping_cont n).mono hi) hf
    (fun _ hx => hT.total_nonneg (hi hx) n) (fun _ hx => hT.damping_nonneg n (hi hx))
    (fun _ hx => by
      rw [← neg_div]
      exact hT.differential_on h.coefficient (mul_pos o.pos hs.pos).le h.energy.envelope hH
        (o.scaled hs.pos hn) (o.low n hn) ⟨hx.1,hx.2.trans_le ht.2⟩)
  refine hw.trans ?_
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  have cp : ContinuousOn P (Icc B.start t) := (hT.clock.continuousPotential hp J).mono hi
  have cg := cp.rexp.mul hf
  have cj := (continuousOn_const (c := R₁)).mul hf
  rw [← uIcc_of_le ht.1] at cg cj
  have hg := h.toIncoming.square_growth hs
  exact add_le_add (mul_le_mul_of_nonneg_right hg.last
      (hT.total_nonneg (left_mem_Icc.mpr B.time) n))
    (intervalIntegral.integral_mono_on ht.1 cg.intervalIntegrable cj.intervalIntegrable
      (fun _ hx => mul_le_mul_of_nonneg_right (hg.upper (hi hx)) (hT.forcing_nonneg n hH.le (hi hx))))

theorem squares_small (o : FixedOrder i κ E D₁ Λ n₀) (hH : 0 < H)
    (hs : Admissible i ρ L G n ε) (hn : n₀ ≤ n) :
    let f := chart u w ρ
    let c := fraction i * ε
    Top.budget B f n c ≤ (1 + topCost i ρ L n * ε ^ ((46:ℝ)/5)) *
      Top.initialCost B f n c H (stateBound i ρ L κ M) :=
  h.squares_prefix o hH hs hn (right_mem_Icc.mpr B.time)

end FixedCell
end MHDFourCusp.Terminal.EntranceCell
end
