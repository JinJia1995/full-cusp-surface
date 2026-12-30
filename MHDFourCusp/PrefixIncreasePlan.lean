import MHDFourCusp.PrefixIncreaseReady
import MHDFourCusp.PrefixSupFromClock

/-! Select all upper and lower coefficient prices before the amplitude.
The central derivative threshold is selected only after the projected
row cost is fixed. It is independent of the top-order threshold. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box)
open Hierarchy (sliceSup augmented direct damping EndSigns)

structure IncreasePlan (i : Family) (κ R D D₂ A S G G₀ : ℝ) (N : ℕ) where
  Λ : ℝ
  k : PrefixCosts i κ R D D₂ A Λ
  p : PrefixProjectedCosts i κ R (Hierarchy.bigBound S R G k.S) N
  rows : PrefixRowCost i κ R D A
  w : UnitUpperCosts i κ R D N S G k.S
  central : LowerTest.projectedLevel N (p.cost G₀ S) rows.L₂ k.M k.H ≤ Λ
  unit : ∀ {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c J : ℝ},
    0 < ε → ε ≤ 1 → f.e = branch i ε → k.Ready ψ b f ε c →
    b.On (fun x => SmallCoefficient.Low f x ε J) → w.X*J*ε ≤ allowance i →
    Recovery.UnitDensity b f w.B k.M k.H

theorem choose_increase_plan {i : Family} {κ H R D D₂ A S G G₀ : ℝ} {N : ℕ}
    (hr : LowRadius i κ H) (hD : 0 ≤ D) (hS : 1 ≤ S) :
    Nonempty (IncreasePlan i κ R D D₂ A S G G₀ N) := by
  obtain ⟨core⟩ := prefix_core_costs hr R D D₂ A
  obtain ⟨rows⟩ := prefix_row_cost hr R D A
  obtain ⟨p⟩ := prefix_projected_costs (U := Hierarchy.bigBound S R G core.S) hr
    ((zero_le_one.trans hS).trans (le_max_left S _)) R N
  let Λ := LowerTest.projectedLevel N (p.cost G₀ S) rows.L₂ core.M core.H
  obtain ⟨ν₀,Δ,hplan⟩ := LowerMatrix.plan core.G Λ core.coeff.large core.test.metric (fraction_pos i)
  let k : PrefixCosts i κ R D D₂ A Λ :=
    ⟨core.S,core.M,core.H,core.G,core.L,ν₀,Δ,core.drift,core.test,core.cross,core.coeff,hplan⟩
  obtain ⟨w,hB,hu⟩ := choose_unit_upper (G := G) (N := N) hr k hD hS
  exact ⟨⟨Λ,k,p,rows,w,le_rfl,fun he hε eq ready low small => hu he hε eq ready low small⟩⟩

namespace IncreasePlan
variable {i : Family} {κ R D D₂ A S G G₀ : ℝ} {N : ℕ}
  (p : IncreasePlan i κ R D D₂ A S G G₀ N)

def gain₉ (C : ℝ) := max 0 (Hierarchy.rate N (fraction i) p.k.S) +
  C*LowerTest.sourceFee N (Hierarchy.bigBound S R G p.k.S) p.w.T p.rows.L₂ (fraction i)
def gain₄ (C H₀ : ℝ) := max 0 (p.w.price₄ p.k.M p.k.H H₀ (fraction i) 1 C)
def gain₁ (C : ℝ) := max 0 (p.w.price₁ p.k.H 1 C) +
  C*LowerTest.slowFee N (Hierarchy.bigBound S R G p.k.S) p.w.T p.rows.L₂ p.k.η p.k.price

/-- Both the shift condition and the endpoint bound can be imposed
on the amplitude, independently of the endpoint or chart. -/
theorem small {J H₀ C W V A₀ K_e : ℝ} (hW : 0 < W) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p.w.X*(J+1)*ε ≤ allowance i ∧
      (Real.exp (ShortStrip.threeGain A₀ (fraction i) (p.gain₉ C) (p.gain₄ C H₀) (p.gain₁ C) ε)-1)*V +
        Real.exp (ShortStrip.threeGain A₀ (fraction i) (p.gain₉ C) (p.gain₄ C H₀) (p.gain₁ C) ε)*(2*K_e*ε^42) ≤ W := by
  have hshift : ContinuousAt (fun ε : ℝ => p.w.X*(J+1)*ε) 0 := by fun_prop
  have hlim : ∀ᶠ ε : ℝ in 𝓝 0, p.w.X*(J+1)*ε < allowance i :=
    hshift.eventually_lt continuousAt_const (by simpa using allowance_pos i)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hlim,
    ShortStrip.three_gain_small A₀ (fraction i) (p.gain₉ C) (p.gain₄ C H₀) (p.gain₁ C) V K_e W hW]
    with ε h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

theorem eventually_increase {J O H₀ C W V A₀ K_e C₀ : ℝ} {n₀ : ℕ}
    (o : FixedOrder i κ R J O n₀) (mc : MassControl i κ (R+1) C)
    (hW : 0 < W) (hD : 0 ≤ D) (hH : 0 < H₀) (hn : n₀ ≤ N)
    (hG : 1 ≤ G₀) (hS : 0 ≤ S) (hB : C₀+3 ≤ S) (he' : 0 ≤ K_e) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart},
      p.k.Ready ψ b f ε (fraction i) → f.e = branch i ε →
      b.On (fun x => SmallCoefficient.Low f x ε (J+1)) →
      Top.Envelope f.e rest κ H₀ → EndSigns b f G →
      (∀ t ∈ Icc b.start b.stop, sliceSup b f N S t) →
      b.On (fun x => ∀ α : Word, α.length ≤ 13 → ‖(jet α (state f) x).2.2‖ ≤ (C₀+3)*ε^2) →
      (∀ t ∈ Icc b.start b.stop, Top.μ b f t ^ (1/10 : ℝ) ≤ G₀*ε) →
      ShortStrip.Scale (Top.μ b f) b.start (fraction i*ε) A₀ (fraction i) ε →
      b.stop-b.start ≤ 2*ε^50 → ContDiff ℝ 1 ψ →
      augmented b f ψ (p.k.ν₀/ε) N b.start ≤ V →
      (∀ t ∈ Ico b.start b.stop, Hierarchy.collars b f ψ (p.k.ν₀/ε) N t ≤ K_e/ε^8) →
      Increase b f N W := by
  filter_upwards [p.small (J := J) (H₀ := H₀) (C := C) (V := V) (A₀ := A₀) (K_e := K_e) hW,
    Ioc_mem_nhdsGT zero_lt_one] with ε hs he
  intro ψ b f ready eq low env ends sup res sc scale dur smooth initial edge
  have unit := p.unit he.1 he.2 eq ready low hs.1
  exact increase_on_ready mc o p.rows p.p ready he.1 he.2 hD eq hn unit low env hH ends sup
    hG hB hS res sc p.central scale dur smooth initial he' edge hs.2

end IncreasePlan

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.choose_increase_plan

#print axioms MHDFourCusp.Terminal.EntranceCell.IncreasePlan.small
#print axioms MHDFourCusp.Terminal.EntranceCell.IncreasePlan.eventually_increase
