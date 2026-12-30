import MHDFourCusp.GeneralCorePrices
import MHDFourCusp.GeneralAwayRestart
import MHDFourCusp.FirstLocal

/-!
# Recover a horizontal restart slice using the twelve incoming spatial derivatives
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open FullBoundary (Problem Development Greatest)
open PressureWord.Top.Joint
open PressureWord.Top.Joint.Fiber (Budget PencilBounds MeasuredPencil coreWidth coreWidth_pos)
open CartesianEnergy.FiniteLimit (along)
open Cartesian (time spaceProj)
open FullCover (Angles)
open FullAtlas (event event_coordinates)
open PressureRows (Eigen label)
open Cauchy.FirstLimit (gap reach reach_pos ledge)
open scoped ContDiff
variable {β ε ρ X τ₀ t₀ r t W₁ D₀ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
  {u : ∀ j, Development (Cauchy.problem S (g₁ j))} {v : Development (Cauchy.problem S g₀)}
  {G : ℝ → ℝ} {i : Family} {e : Eigen} {b : PencilBounds} {m : ℕ}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {A Y : ℕ → Angles → ℝ} {T Z : Angles → ℝ}

theorem slice_ready {H s σ : ℝ} {x : Space} (hσ : 0 < σ) (hs : 0 < s)
    (good : Slab.Physical v)
    (fee : ∀ n, 1 ≤ n → n ≤ 12 → σ^n * (3^n*H) ≤ 1/8)
    (bounds : ∀ z : Point, clock z = s → ‖spaceProj 2 z-x‖ ≤ 2*σ → WordBounds v β ρ H z) :
    Collar.Base v v.sol s σ x ∧
      Collar.Slice (fun y => Collar.slab v.sol s (x+σ • y)) 6 β (ρ/2) := by
  constructor
  · intro z ht hx
    have eq : clock z = s := ht
    have pos := hs.trans_eq eq.symm
    obtain ⟨mem,sm,_⟩ := bounds z eq (hx.le.trans (by linarith only [hσ]))
    refine ⟨mem,sm,?_⟩
    filter_upwards [v.nhds_of_pos mem pos,
      clock.continuous.continuousAt.eventually (lt_mem_nhds pos)] with w hw hp
    exact ((good w hw).2 hp).2.1
  apply slice_of_disk hσ
  intro y hy
  obtain ⟨_,sm,state,letters⟩ := bounds (Fiber.atLabel s y) (Collar.instant _ _)
    (by rw [Collar.projected]; exact hy)
  refine ⟨sm.comp y (f := Fiber.atLabel s)
    (contDiffAt_const.add (Cartesian.spatial 2).contDiff.contDiffAt),state,?_⟩
  intro n hn hm
  have word : ∀ α : Word n, ‖spaceJet α v.sol (Fiber.atLabel s y)‖ ≤ H :=
    fun α => letters _ (by simp only [List.length_map,List.length_ofFn]; exact hm)
  have hH : 0 ≤ H := (norm_nonneg _).trans (letters [] (by decide))
  exact (mul_le_mul_of_nonneg_left (ReferenceComparison.spatial_norm sm hH word)
    (pow_pos hσ _).le).trans (fee n hn hm)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.slice_ready
