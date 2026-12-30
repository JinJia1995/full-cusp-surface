import MHDFourCusp.GeneralEntranceResidualWords
import MHDFourCusp.LowerMatrixUnits

/-!
# Normalized jets of all the physical pressure variables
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
local notation (name := entryPacked) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Eigen Slopes Axis)
open PressureWord (Q)
open PressureWord.LowerMatrix (normalized)
variable {S : Type} {σ : S → Sample c i B J N k n} {K : Set Args} {e : Eigen} {a j : ℕ}

theorem scaled_slopes (hk : j+1 ≤ k) (hN : j ≤ N) (hn : a+1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (fun (s : Σ₁) y =>
      (s.ε^a)⁻¹ • (fun u => s.cross u y : Slopes)) :=
  SmoothJetBound.pi (fun u => cross_scaled hk hN hn hJ h₂ u)

theorem scaled_drift (hk : j+1 ≤ k) (hN : j ≤ N) (hn : a+1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (fun (s : Σ₁) y =>
      (s.ε^(a+1))⁻¹ • (fun u => s.drift u y : Axis → State)) :=
  SmoothJetBound.pi (fun u => drift_scaled hk hN hn hJ h₂ u)

theorem weak_scaled (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 51*(j+1)+3 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (he : BranchOn i e K) (h : ∀ s, (σ s).Both K)
    (ha : a+1 ≤ 3) :
    SmoothJetBound (target ∘ σ) j (fun s y =>
      ((σ s).ε^(a+1))⁻¹ • (PressureWord.state ((σ s).chart e) y).2.2) :=
  (V_scaled hk hN hn hJ h₂ he h ha).prod
    (resample (scaled_drift (a := a) hk hN (by omega) hJ h₂) σ)

def packed (s : Σ₁) (e : Eigen) := normalized s.ε ∘ PressureWord.state (s.chart e)

theorem normalized_words (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 51*(j+1)+3 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) (he : BranchOn i e K) (h : ∀ s, (σ s).Both K) :
    SmoothJetBound (target ∘ σ) j (fun s => (σ s).packed e) := by
  have w := weak_scaled hk hN hn hJ h₂ he h (by decide : 0+1 ≤ 3)
  rw [Nat.zero_add] at w
  simp only [pow_one] at w
  have u : SmoothJetBound target j (resolved : Σ₁ → Point → State) :=
    resolved_words (by omega) (by omega) (by omega) hJ h₂
  have sl : SmoothJetBound target j (fun (s : Σ₁) y => (fun u => s.cross u y : Slopes)) :=
    SmoothJetBound.pi (fun u => cross_words hk hN (by omega) hJ h₂ u)
  have g := (thickness_words (c := c) (i := i) (B := B) hk hN (by omega) hJ h₂).prod sl
  exact (resample u σ).prod ((resample g σ).prod w)

theorem uniform_normalized (c : PlaneBounds) (B : ℝ) (hk : j+1 ≤ k) (hN : j ≤ N)
    (hn : 51*(j+1)+3 ≤ n) (hJ : 1 < J) (h₂ : 2 ≤ k) (he : BranchOn i e K) :
    ∃ C ≥ (0:ℝ), ∀ s : Sample c i B J N k n, s.Both K →
      ∀ α : Word, α.length ≤ j → ‖PressureWord.jet α (s.packed e) s.target‖ ≤ C := by
  let T := {s : Sample c i B J N k n // s.Both K}
  have h := normalized_words hk hN hn hJ h₂ he (σ := fun s : T => s.val)
    (fun s => s.property)
  obtain ⟨C,hC,hb⟩ := PressureWord.Ordinary.uniform_words
    (Q := fun s : T => s.val.packed e) (z := fun s => s.val.target) (N := j)
    (fun _ α _ len => h.2 α len)
  exact ⟨C,hC,fun s hs α hα => hb α hα ⟨s,hs⟩⟩

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.scaled_slopes
#print axioms MHDFourCusp.MHD.General.Entry.Sample.scaled_drift
#print axioms MHDFourCusp.MHD.General.Entry.Sample.weak_scaled
#print axioms MHDFourCusp.MHD.General.Entry.Sample.normalized_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.uniform_normalized
