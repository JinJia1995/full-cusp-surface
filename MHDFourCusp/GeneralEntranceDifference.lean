import MHDFourCusp.GeneralEntranceTravel

/-!
# No loss of powers of the amplitude in the pullback of the physical error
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
local notation (name := entryDifference) "Σ₁" => Sample c i B J N k n

def error (s : Σ₁) := s.V-planeLift s.U
def perturbation (s : Σ₁) (y : Point) := (s.ε^n)⁻¹ • s.error y
def observed (s : Σ₁) := s.V ∘ s.travel
def delta (s : Σ₁) (y : Point) := s.observed y - s.basic y

theorem observed_at (s : Σ₁) : s.observed s.raw = s.V s.physical := by
  rw [observed,Function.comp_apply,s.travel_map]

theorem delta_identity (s : Σ₁) : s.delta = s.error ∘ s.travel := by
  funext y
  simp only [delta,observed,← s.lift_germ,error,Pi.sub_apply,Function.comp_apply]

theorem signal_smooth (s : Σ₁) : ContDiffAt ℝ ∞ s.error s.physical :=
  (s.smooth _ s.actual).sub (s.ready.inlet.base_smooth s.old s.θ)

theorem perturbation_words : SmoothJetBound physical k (perturbation : Σ₁ → Point → State) := by
  refine ⟨fun s => contDiffAt_const.smul s.signal_smooth,?_⟩
  intro α len
  refine ⟨1,zero_le_one,?_⟩
  intro s
  let L := (s.ε^n)⁻¹ • ContinuousLinearMap.id ℝ State
  have price : ‖PressureWord.jet α s.error s.physical‖ ≤ s.ε^n :=
    (s.ready.work _ s.actual).2 α len
  change ‖PressureWord.jet α (fun y => L (s.error y)) s.physical‖ ≤ 1
  rw [show PressureWord.jet α (fun y => L (s.error y)) s.physical =
    L (PressureWord.jet α s.error s.physical) from jet_linear s.signal_smooth L α]
  change ‖(s.ε^n)⁻¹ • PressureWord.jet α s.error s.physical‖ ≤ 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos s.pos _)),← div_eq_inv_mul]
  exact (div_le_one (pow_pos s.pos _)).mpr price

theorem physical_difference {j : ℕ} (hk : j ≤ k) (hn : j ≤ N+1) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^n)⁻¹ • s.delta y) := by
  have h₁ : SmoothJetBound (fun s : Σ₁ => s.travel s.raw) j perturbation := by
    simp only [travel_map]
    exact shorter perturbation_words hk
  have h₂ : PositiveJetBound raw j (travel : Σ₁ → Point → Point) :=
    ⟨travel_positive.1,fun _ pos len => travel_positive.2 _ pos (len.trans hn)⟩
  apply (h₁.pull_clock_positive h₂).germ
  intro s
  filter_upwards with y
  rw [s.delta_identity]; rfl

theorem difference {j a : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) (ha : a ≤ n) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^a)⁻¹ • s.delta y) :=
  lower_power pos unit ha (physical_difference hk hN)

theorem delta_words {j : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) :
    SmoothJetBound raw j (delta : Σ₁ → Point → State) := by
  simpa only [pow_zero,inv_one,one_smul] using
    difference (c := c) (i := i) (B := B) (J := J) hk hN (Nat.zero_le n)

theorem observed_words {j : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) :
    SmoothJetBound raw j (observed : Σ₁ → Point → State) := by
  have b : SmoothJetBound raw j (basic : Σ₁ → Point → State) := shorter base_words hN
  apply (b.add (delta_words hk hN)).germ
  intro s
  filter_upwards with y
  rw [delta,add_sub_cancel]

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.observed_at
#print axioms MHDFourCusp.MHD.General.Entry.Sample.delta_identity
#print axioms MHDFourCusp.MHD.General.Entry.Sample.signal_smooth
#print axioms MHDFourCusp.MHD.General.Entry.Sample.perturbation_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.physical_difference
#print axioms MHDFourCusp.MHD.General.Entry.Sample.difference
#print axioms MHDFourCusp.MHD.General.Entry.Sample.delta_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.observed_words
