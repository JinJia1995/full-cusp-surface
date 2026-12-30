import MHDFourCusp.GeneralEntranceReady

/-!
# Mixed derivatives of the physical graph without an absolute position bound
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
local notation (name := entryPosition) "Σ₁" => Sample c i B J N k n

open PressureRows (Slopes)
variable {j : ℕ}

theorem time_words (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 3 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (fun s : Σ₁ => step none s.atlas) := by
  have hd : SmoothJetBound target j (fun (s : Σ₁) y => (s.ε^2)⁻¹ * s.slip y) :=
    slip_words hk hN hn hJ h₂
  have hv : SmoothJetBound target j (baseSpeed : Σ₁ → Point → ℝ) :=
    (baseAt_words (by omega) (by omega) (by omega) hJ (by omega)).comp
      c.compact baseAt_mem (fun _ hz => eigenvalue_smooth i (c.zone hz).1)
  have hs : SmoothJetBound target j (slip : Σ₁ → Point → ℝ) := by
    have h := lower_power (p := target) (f := slip) (r := fun s : Σ₁ => s.ε)
      pos unit (by decide : 0 ≤ 2) hd
    simpa only [pow_zero,inv_one,one_smul] using h
  exact (hv.sub hs).germ fun s => s.velocity_formula h₂

theorem steps (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 3 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (v : Index) :
    SmoothJetBound target j (fun s : Σ₁ => step v s.atlas) := by
  cases v with
  | none => exact time_words hk hN hn hJ h₂
  | some l =>
    refine Fin.cases (motive := fun q => SmoothJetBound target j
      (fun s : Σ₁ => step (some q) s.atlas)) ?_ ?_ l
    · exact thickness_words hk hN (show 1 ≤ n by omega) hJ h₂
    · intro u
      exact cross_words hk hN (show 1 ≤ n by omega) hJ h₂ u

theorem position_bound (c : PlaneBounds) (i : Family) (B : ℝ) (hk : j+1 ≤ k)
    (hN : j ≤ N) (hn : 3 ≤ n) (hJ : 1 < J) (h₂ : 2 ≤ k) :
    ∃ A ≥ (0:ℝ), ∀ s : Sample c i B J N k n, ∀ α : Word, α.length ≤ j+1 →
      0 < α.length → |PressureWord.jet α s.atlas s.target| ≤ A := by
  choose C pos bound using fun v => uniform_bound
    (steps (c := c) (i := i) (B := B) hk hN hn hJ h₂ v)
  obtain ⟨A,hA⟩ := (Set.finite_range C).bddAbove
  refine ⟨A,(pos none).trans (hA (mem_range_self none)),?_⟩
  rintro s (_|⟨v,α⟩) h hp
  · simp at hp
  rw [List.length_cons] at h
  rw [jet_cons,← Real.norm_eq_abs]
  exact (bound v s α (by omega)).trans (hA (mem_range_self v))

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.time_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.steps
#print axioms MHDFourCusp.MHD.General.Entry.Sample.position_bound
