import MHDFourCusp.GeneralIncomingData
import MHDFourCusp.GeneralStripCombine
import MHDFourCusp.GeneralPencilRecenter

/-!
# Uniform amplitude threshold for all incoming physical conclusions
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullSine (X)
open FullAtlas (event)
open PressureEnergy (Point Space)
open PressureRows (Eigen label)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (PencilBounds MeasuredPencil coreWidth ambient remainder)
open PressureWord.Top.Joint.Fiber.Roof (since attach)
open PressureWord.Top.Joint.EntryEnergy (FamilyBounds)
open CartesianEnergy.FiniteLimit
open MHDFourCusp.Cauchy (TorusPeriodic)
open scoped ContDiff
variable {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
  {u : ∀ j, Development (Cauchy.problem S (g₁ j))} {v : Development (Cauchy.problem S g₀)}
  {i : Family} {b : PencilBounds} {e : Eigen} {n : ℕ}
  {β ε ρ W τ x D : ℝ} {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {T Y : Angles → ℝ}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

theorem incoming_ready (i : Family) (b : PencilBounds) (hn : 1 ≤ n) :
    ∃ c : IncomingBounds, ∀ᶠ ε in 𝓝[>] (0:ℝ), IncomingReady i b c n ε := by
  have hr : 0 < b.r/4 := div_pos b.radius (by norm_num)
  obtain ⟨A,H,K,l,J,V,hA,hH,hK,hl,hJ,hV,get⟩ :=
    incoming_given_at b.w i b.curve b.M hr b.cost
  let c : IncomingBounds := ⟨A,H,K,l,J,V,hA,hH,hK,hl,hJ,hV⟩
  refine ⟨c,?_⟩
  filter_upwards [get,higher_limit_at b.w i b.M hn (H₀ := b.H) hr,small_entry b.M hr,
    self_mem_nhdsWithin] with ε read lift tiny he
  change 0 < ε at he
  intro β ρ W τ x D e S g₀ g₁ u v S₁ Y₁ T Y hb press hD mag oriented h p
  let a := fun j => (p j).lift press
  let line := fun j => (a j).pencil
  have base := (p 0).branch_at (tiny.le.trans (half_le_self hr.le))
  have chart := read (v := v) (T := T) (X₀ := Y) (τ := τ) (x := x)
    (ρ := fun j => (a j).ρ) (c' := fun j => (a j).c) (A' := fun j => (a j).A)
    base (gauge_ne i hb) mag.signed oriented line h.start
    (fun j => ⟨(a j).width,(a j).left,(a j).right,(a j).bottom,(a j).top,
      (a j).src,(a j).row,(a j).close⟩)
    (fun j => (a j).angles.measured) (fun j => (a j).angles.time)
    (fun z => (h.columns.time z).1) h.columns.clocks h.columns.places
    h.live_data h.located.smooth
  apply h.incoming hb he mag (c := c)
  exact lift (ρ := fun j => (a j).ρ) (τ := τ) base D hD line b.curve h.start
    (fun j => ⟨(a j).width,(a j).left,(a j).right,(a j).bottom,(a j).top⟩)
    (fun j => (a j).high) (fun j z m hm => ((a j).angles.measured z m hm).1)
    (fun j => (a j).angles.time) (fun z => (h.columns.time z).1)
    h.columns.clocks h.located.smooth chart

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.incoming_ready
