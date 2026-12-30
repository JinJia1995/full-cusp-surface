import MHDFourCusp.GeneralEntrancePacked

/-!
# Uniform constants for derivatives in physical units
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
variable {S E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : S → Point} {N : ℕ} {r : S → ℝ} {f : S → Point → E}

theorem uniform_bound (h : SmoothJetBound p N f) :
    ∃ A ≥ (0:ℝ), ∀ s, ∀ α : Word, α.length ≤ N → ‖PressureWord.jet α (f s) (p s)‖ ≤ A := by
  obtain ⟨A,hA,b⟩ := PressureWord.Ordinary.uniform_words (Q := f) (z := p) (N := N)
    (fun _ α _ ha => h.2 α ha)
  exact ⟨A,hA,fun s α hα => b α hα s⟩

theorem physical_scale (hr : ∀ s, 0 < r s)
    (h : SmoothJetBound p N (fun s y => (r s)⁻¹ • f s y)) :
    ∃ A ≥ (0:ℝ), ∀ s, ∀ α : Word, α.length ≤ N → ‖PressureWord.jet α (f s) (p s)‖ ≤ A * r s := by
  obtain ⟨A,hA,b⟩ := uniform_bound h
  refine ⟨A,hA,fun s α hα => ?_⟩
  let L := r s • ContinuousLinearMap.id ℝ E
  have eq : f s = fun y => L ((r s)⁻¹ • f s y) := by
    funext y
    exact (smul_inv_smul₀ (hr s).ne' (f s y)).symm
  have eq' := jet_linear (h.1 s) L α
  rw [eq,eq']
  change ‖r s • (PressureWord.jet α (fun y => (r s)⁻¹ • f s y) (p s))‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr s),mul_comm]
  exact mul_le_mul_of_nonneg_right (b s α hα) (hr s).le

theorem physical_value (hr : ∀ s, 0 < r s)
    (h : SmoothJetBound p N (fun s y => (r s)⁻¹ • f s y)) :
    ∃ A ≥ (0:ℝ), ∀ s, ‖f s (p s)‖ ≤ A * r s := by
  obtain ⟨A,hA,b⟩ := physical_scale hr h
  exact ⟨A,hA,fun s => b s [] (Nat.zero_le _)⟩

theorem eventually_small (A : ℝ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), A*ε ≤ C :=
  eventually_nhdsWithin_of_eventually_nhds
    (((show ContinuousAt (fun x : ℝ => A*x) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hC)).mono fun _ h => h.le)

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.uniform_bound
#print axioms MHDFourCusp.MHD.General.Entry.physical_scale
#print axioms MHDFourCusp.MHD.General.Entry.physical_value
#print axioms MHDFourCusp.MHD.General.Entry.eventually_small
