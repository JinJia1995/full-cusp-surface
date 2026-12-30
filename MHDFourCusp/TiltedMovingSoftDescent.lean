import MHDFourCusp.TiltedMovingSoftLayer

/-!
# Descending to any fixed lower level on the original positive cell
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

variable {p : LayerPlan} {k : Cut} {b : Box} {μ : ℝ → ℝ} {ε s E : ℝ} {n : ℕ}

/-- The first order in the descending argument uses the full physical
mass, including its inverse-spacing correction. -/
theorem WeightedCell.first (h : WeightedCell p k b μ ε) (hN : 0 < p.N)
    (mass : ∀ s ∈ Icc b.start b.stop, k.UncutMass b ε (μ s) s E) :
    AtLevel p k b μ ε p.N E := by
  intro u hu
  obtain ⟨_,_,mat⟩ := h.material
  rw [lowerScale,Higher.level_top hN,Higher.base_at_one,← h.order]
  have int := plain_integrable k.N ε (μ u) (mat.germs u hu)
  refine ⟨int,(integral_mono int (mass u hu).1 ?_).trans (mass u hu).2⟩
  intro z
  have hm := (h.clock.pos _ hu).le
  exact Higher.plain_le k.q k.F ε k.N (event u z) hm (hm.trans (h.min u hu z).1)

theorem LayerPlan.descend (p : LayerPlan) (hn : 23 ≤ n) (hN : n+1 ≤ p.N) (hE : 0 ≤ E) :
    ∃ F ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {k : Cut} {b : Box} {μ : ℝ → ℝ},
      WeightedCell p k b μ ε → AtLevel p k b μ ε (n+1) E → AtLevel p k b μ ε n F := by
  let D := uncutPrice n p.M p.L (p.entry+1) p.cap p.η p.face p.a p.d
  refine ⟨max 0 D,le_max_left _ _,?_⟩
  filter_upwards [p.layer hn hN hE,Ioo_mem_nhdsGT zero_lt_one] with ε step he
  intro k b μ cell prev s hs
  have current : k.lowerEnergy b n (lowerScale p.N n (μ b.start) μ) s ≤ p.entry+1 :=
    step (cell.restrict hs) (prev.restrict hs)
  have ha := Higher.level_mem (by omega : 0 < n) (by omega : n ≤ p.N)
  have bound := (Higher.upper ha.1.le (cell.clock.pos _ hs) (Closing.fall cell.clock hs)).trans
    (cell.bound he _ (left_mem_Icc.mpr b.time))
  have wc := Higher.base_clock cell.clock ha
  obtain ⟨_,_,mat⟩ := cell.material
  have uncut := cell.regular.lower_uncut hs (cell.point _ hs) (mat.germs _ hs)
    cell.size.1 hn (hN.trans_eq cell.order.symm) he.2.le p.hcap p.hη
    ⟨wc.pos _ hs,Hierarchy.clock_le_one wc hs⟩ bound current (cell.floor _ hs) cell.collar
  exact ⟨uncut.1,uncut.2.trans (le_max_right _ D)⟩

theorem LayerPlan.all_levels (p : LayerPlan) (hn : 23 ≤ n) (hN : n ≤ p.N) (hE : 0 ≤ E) :
    ∃ F ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {k : Cut} {b : Box} {μ : ℝ → ℝ},
      WeightedCell p k b μ ε → (∀ s ∈ Icc b.start b.stop, k.UncutMass b ε (μ s) s E) →
      AtLevel p k b μ ε n F := by
  generalize hd : p.N-n = l
  induction l generalizing n with
  | zero =>
    have eq : n = p.N := by omega
    subst n
    exact ⟨E,hE,Eventually.of_forall fun _ _ _ _ h => h.first (by omega)⟩
  | succ l ih =>
    obtain ⟨B,hB,hprev⟩ := ih (n := n+1) (by omega) (by omega) (by omega)
    obtain ⟨F,hF,next⟩ := p.descend hn (by omega) hB
    refine ⟨F,hF,?_⟩
    filter_upwards [hprev,next] with ε prev step
    exact fun {_ _ _} h mass => step h (prev h mass)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.WeightedCell.first
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.LayerPlan.descend
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.LayerPlan.all_levels
