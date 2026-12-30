import MHDFourCusp.TiltedRestart27Slots

/-!
# One Cartesian bound after fixing a positive spacing and a word budget

The bound is independent of the profile, the data, the smoothing index,
the clock and the chart. The positive spacing is used only to pass to a
limit at an interior point.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Set Filter Topology
open PressureRows (Chart)
open scoped ContDiff

theorem uniform_cartesian {δ B : ℝ} (N : ℕ) (hδ : 0 < δ) (hB : 0 ≤ B)
    {K : Set State} (hK : IsCompact K) (safe : K ⊆ Ω) :
    ∃ C ≥ (0:ℝ), ∀ {q : Chart} {x : Point},
      Smooth q x → δ ≤ q.J x → q.U x ∈ K →
      (∀ α : Word, α.length ≤ N → ‖jet α (state q) x‖ ≤ B) →
      ∀ α : Word, α.length ≤ N → ‖jet α q.u (q.graph x)‖ ≤ C := by
  let S := {v : Chart × Point // Smooth v.1 v.2 ∧ δ ≤ v.1.J v.2 ∧ v.1.U v.2 ∈ K ∧
    ∀ α : Word, α.length ≤ N → ‖jet α (state v.1) v.2‖ ≤ B}
  let q := fun p : S => p.1.1
  let z := fun p : S => p.1.2
  have h : SmoothJetBound z N (fun p => state (q p)) :=
    ⟨fun p => p.2.1.packed,fun α hα => ⟨B,hB,fun p => p.2.2.2.2 α hα⟩⟩
  obtain ⟨C,hC,limit⟩ := varying_cartesian (g := q) (z := z) hδ (fun p => p.2.2.1)
    (fun p => p.2.1) h hK safe (fun p => p.2.2.2.1)
  exact ⟨C,hC,fun {g x} sm floor range bound α hα =>
    limit α hα ⟨(g,x),sm,floor,range,bound⟩⟩

end MHDFourCusp.MHD.PressureWord.Ordinary
end
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.uniform_cartesian
