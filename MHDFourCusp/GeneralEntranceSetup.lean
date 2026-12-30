import MHDFourCusp.GeneralEntranceRecord
import MHDFourCusp.TiltedJointEntryProfiles
import MHDFourCusp.TiltedMovingSupport

/-!
# Choosing the size of the clock family before the energy order
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entrySetup) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen Chart Axis dy)
open PressureEnergy (Box Space)
open PressureWord.Top (Cell)
open PressureWord.Top.Joint
open PressureWord.Top.Joint.Fiber (uniformClockCost torusPencil)
open PressureWord.Top.Joint.EntryEnergy (charge)
open PressureWord.Top.Joint.Cut (PaidAtWidth)
open FullBoundary (Development Greatest)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {e : Eigen} {u : State} {r δ ε η a κ τ P : ℝ}

def Prices.two (p : Prices) := uniformClockCost 2 p.V
def Prices.budget (p : Prices) := max p.two (uniformClockCost 13 p.L)
def Prices.words (p : Prices) := p.Z+1

theorem Prices.two_nonneg (p : Prices) : 0 ≤ p.two := by
  have := p.hV
  unfold two uniformClockCost
  positivity

theorem Prices.covered (p : Prices) : p.two ≤ p.budget := le_max_left _ _
theorem Prices.initial (p : Prices) : uniformClockCost 13 p.L ≤ p.budget := le_max_right _ _
theorem Prices.budget_nonneg (p : Prices) : 0 ≤ p.budget := p.two_nonneg.trans p.covered
theorem Prices.words_pos (p : Prices) : 0 < p.words := add_pos_of_nonneg_of_pos p.hZ one_pos
theorem Prices.charge_pos (p : Prices) (i : Family) : 0 < charge i p.K (6*0) := by
  simpa [charge] using add_pos_of_nonneg_of_pos p.hK one_pos

def Prices.cover (p : Prices) (i : Family) (hκ : 0 < κ) : Fiber.Prices :=
  ⟨i.k/2,κ/2,2*p.words,1,charge i p.K (6*0),p.budget+1,
    half_pos i.k_pos,half_pos hκ,mul_pos two_pos p.words_pos,zero_le_one⟩

def Prices.paid (p : Prices) (i : Family) (hκ : 0 < κ)
    (δ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (E d : ℝ) : Fiber.Budget :=
  Fiber.fieldBudget hκ δ Δ E p.budget (charge i p.K (6*d)) hΔ p.budget_nonneg

def Prices.setup (p : Prices) (i : Family) (hκ : 0 < κ)
    (δ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (E : ℝ) : Fiber.Setup :=
  ⟨p.paid i hκ δ hΔ E 0,i.k/2,κ/2,p.words,half_pos i.k_pos,half_pos hκ,
    p.words_pos,p.charge_pos i⟩

theorem Prices.setup_prices (p : Prices) (i : Family) (hκ : 0 < κ)
    (δ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (E : ℝ) :
    (p.setup i hκ δ hΔ E).prices = p.cover i hκ := rfl

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Prices.two_nonneg
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Prices.covered
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Prices.initial
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Prices.budget_nonneg
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Prices.words_pos
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Prices.charge_pos
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Prices.setup_prices
