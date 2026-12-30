import MHDFourCusp.GeneralGraphEnergy
import MHDFourCusp.GraphUniform

/-!
# Positive-width graph restart with the physical longitudinal field

The magnetic field b can be fixed after selecting the small amplitude.
The width is independent of the graph, the point of the graph and the
previous development. The state and its far field use the same b.
-/

set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp.StripNorm Cauchy.Native PlaneBlock GraphRestart Set
open scoped ContDiff

theorem graph_energy (b D M L : ℝ) (H : Set State) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ → ℝ) (u : ℝ → State),
      ContDiff ℝ ∞ R → ContDiff ℝ ∞ u →
      (∀ x, D ≤ |x| → u x = background b) → (∀ x, D ≤ |x| → deriv R x = 0) →
      (∀ x, GraphRestart.profile R u x ∈ H) →
      (∀ k : ℕ, k ≤ 6 → ∀ x, ‖iteratedDeriv k u x‖ ≤ M) →
      (∀ k : ℕ, k ≤ 6 → ∀ x, |iteratedDeriv (k+1) R x| ≤ L) →
      SliceBound ax Cauchy.Native.volume (fun _ => background b) H (GraphRestart.lift R u) 0 B := by
  obtain ⟨B,hB,energy⟩ := uniform_energy (background b) D (‖decode‖*M+L*‖axis‖) H
  refine ⟨B,hB,?_⟩
  intro R u hR hu tail flat hH hM hL
  have ht (x : ℝ) (hx : D ≤ |x|) : GraphRestart.profile R u x = background b := by
    rw [GraphRestart.profile,tail x hx,flat x hx,encode,decode_plane (background_plane b),
      zero_smul,add_zero]
  exact energy _ (GraphRestart.profile_smooth hR hu) ht hH (GraphSlice.profile_bound hR hu hM hL)

theorem graph_step {W K : Set State} (ho : IsOpen W) (hw : W ⊆ safe)
    (hc : IsCompact K) (hk : K ⊆ W) (b D M L : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (R : ℝ → ℝ) (u : ℝ → State),
      ContDiff ℝ ∞ R → ContDiff ℝ ∞ u → (∀ x, Plane b (u x)) →
      (∀ x, u x ∈ K) → (∀ x, |deriv R x| ≤ 1/2) →
      (∀ x, D ≤ |x| → u x = background b) → (∀ x, D ≤ |x| → deriv R x = 0) →
      (∀ k : ℕ, k ≤ 6 → ∀ x, ‖iteratedDeriv k u x‖ ≤ M) →
      (∀ k : ℕ, k ≤ 6 → ∀ x, |iteratedDeriv (k+1) R x| ≤ L) →
      ∃ U, Solution (tube W) R u b r U := by
  obtain ⟨B,hB,energy⟩ := graph_energy b D M L (box K)
  obtain ⟨r,hr,solve⟩ := GraphRestart.uniform (tube_open ho) inter_subset_left
    (box_compact hc) (box_sub hk hw) (f := fun _ => background b) contDiff_const
    ⟨0,fun _ _ _ => rfl⟩ hB
  refine ⟨r,hr,?_⟩
  intro R u hR hu pl range slope tail flat hM hL
  have hb (x : ℝ) : GraphRestart.profile R u x ∈ box K :=
    ⟨(u x,deriv R x),⟨⟨range x,(pl x).2.2.1⟩,abs_le.mp (slope x)⟩,rfl⟩
  exact solve R u b hR hu pl (energy R u hR hu tail flat hb hM hL)

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.graph_step
