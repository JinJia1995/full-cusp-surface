import MHDFourCusp.TiltedMovingSoftHigh

/-!
# Unweighted jets from the physical top energy and the entry spacing alone
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open MaterialShrink (energyUnits normalUnits smooth_on_slice energyUnits_lower normalUnits_upper)
open PressureEnergy (Space)
open MeasureTheory
open TerminalTrace (through)
open Cusp.Cell
open MaterialShrink (afterSobolev sqrt_mass_lower)

variable {p : LayerPlan} {k : Cut} {b : Box} {μ : ℝ → ℝ} {ε ρ E : ℝ} {n : ℕ}

theorem LayerPlan.high_entry (p : LayerPlan) (hN : 0 < p.N) (E : ℝ)
    (he : ε ∈ Ioo (0:ℝ) 1) (hρ : 0 < ρ) :
    ∃ B ≥ (0:ℝ), ∀ {k : Cut} {b : Box} {μ : ℝ → ℝ}, WeightedCell p k b μ ε → ρ ≤ μ b.start →
      (∀ s ∈ Icc b.start b.stop, k.UncutMass b ε (μ s) s E) →
      ∀ z : Cell b, ∀ β : Word, β.length+2 ≤ p.N →
        ‖jet β (state k.q ∘ k.F) (event b.start z)‖ ≤ B := by
  obtain ⟨K,hK,sob⟩ := p.high_sobolev E he.1
  let A := Real.sqrt ρ * ρ^((2:ℝ)*p.N)
  have ha : 0 < A := by unfold A; positivity
  have hp := he.1
  refine ⟨max p.low (K/A/ε),le_max_of_le_left p.hlow,?_⟩
  intro k b μ h floor mass z β len
  rcases (Nat.zero_le β.length).eq_or_lt with hz|positive
  · have eq := List.length_eq_zero_iff.mp hz.symm
    subst β
    exact le_max_of_le_left ((MaterialShrink.normalUnits_lower he.1 he.2.le _).trans
      (h.initial z [] (by simp)))
  have first := h.first hN mass
  have price := sob hN le_rfl h first _ (left_mem_Icc.mpr b.time) β positive len z
  have hm := hρ.trans_le floor
  rw [lowerScale,Higher.entry _ hm,← mul_assoc] at price
  have base : A ≤ Real.sqrt (μ b.start) * μ b.start ^ afterSobolev none β :=
    mul_le_mul (Real.sqrt_le_sqrt floor)
      ((Real.rpow_le_rpow hρ.le floor (by positivity : 0 ≤ (2:ℝ)*p.N)).trans
        (Real.rpow_le_rpow_of_exponent_ge hm h.clock.initial (Higher.sobolev_cap none β len)))
      (Real.rpow_nonneg hρ.le _) (Real.sqrt_nonneg _)
  apply le_max_of_le_right
  rw [le_div_iff₀ hp,mul_comm]
  refine (energyUnits_lower hp he.2.le _).trans ?_
  rw [le_div_iff₀ ha,mul_comm]
  exact (mul_le_mul_of_nonneg_right base (norm_nonneg _)).trans price

theorem LayerPlan.high_jets (p : LayerPlan) (hn : 23 ≤ n) (hN : n ≤ p.N)
    (small : Higher.level p.N n*n ≤ 1/10) (hE : 0 ≤ E) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ρ > (0:ℝ), ∃ B ≥ (0:ℝ),
      ∀ {k : Cut} {b : Box} {μ : ℝ → ℝ}, WeightedCell p k b μ ε → ρ ≤ μ b.start →
        (∀ s ∈ Icc b.start b.stop, k.UncutMass b ε (μ s) s E) →
      ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, ∀ β : Word, β.length+3 ≤ n →
        ‖jet β (state k.q ∘ k.F) (event s z)‖ ≤ B := by
  filter_upwards [p.high_drift hn hN small hE,Ioo_mem_nhdsGT zero_lt_one] with ε drift he
  intro ρ hρ
  obtain ⟨B,hB,init⟩ := p.high_entry (by omega) E he hρ
  obtain ⟨A,hA,price⟩ := drift ρ hρ
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro k b μ h floor mass s hs z β len
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans
    (add_le_add (price h floor mass s hs z β len) (init h floor mass z β (by omega)))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.LayerPlan.high_entry
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.LayerPlan.high_jets
