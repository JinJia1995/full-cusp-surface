import MHDFourCusp.CollarPressureWords
import MHDFourCusp.TiltedCollarWordComposition
import MHDFourCusp.TiltedAffineColumn

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Set
open PressureRows (Chart Eigen Args)
open scoped ContDiff

/-- Ordinary Cartesian jets on the regular collar control every
differentiated pulled pressure column. The only lower bound required here
is for the physical pressure slope on the exterior window; no minimum
spacing inside the tilted cell is used. -/
theorem tilted_exterior_pressure_words {S : Type} {q : S → Chart}
    {x : S → Point} {ε : S → ℝ} {e : Eigen} {K : Set Args} {N : ℕ} {d : ℝ}
    (t : S → Point →L[ℝ] ℝ) (d₀ : S → Point) (g : S → Point → ℝ)
    (hd : 0 < d) (hK : IsCompact K) (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (ha : ∀ p, ε p ∈ Ioc (0:ℝ) 1) (hE : ∀ p, (q p).e = e.scaled (ε p))
    (hS : ∀ p, Smooth (q p) (affineClock (t p) (d₀ p) (g p) (x p)))
    (harg : ∀ p, (q p).args (affineClock (t p) (d₀ p) (g p) (x p)) ∈ K)
    (hJ : ∀ p, d ≤ (q p).normalLabel ((q p).graph (affineClock (t p) (d₀ p) (g p) (x p))))
    (hF : SmoothJetBound (fun p => (q p).graph (affineClock (t p) (d₀ p) (g p) (x p))) (N+1)
      (fun p => Chart.normalizedState (ε p) (q p).u))
    (hclock : SmoothJetBound x N (fun p => affineClock (t p) (d₀ p) (g p))) :
    SmoothJetBound x N (fun p => state (q p) ∘ affineClock (t p) (d₀ p) (g p)) := by
  obtain ⟨C,hC,hN⟩ := exterior_pressure_words_with_floor hd hK he ha hE hS harg hJ hF
  have hW : SmoothJetBound (fun p => affineClock (t p) (d₀ p) (g p) (x p)) N
      (fun p => state (q p)) :=
    ⟨fun p => (hS p).packed,fun α hα => ⟨C,hC,hN α hα⟩⟩
  exact hW.pull_clock hclock

end MHDFourCusp.MHD.PressureWord.Ordinary
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.tilted_exterior_pressure_words
