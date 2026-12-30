import MHDFourCusp.TiltedCollarFullMass
import MHDFourCusp.TiltedMassRegularity
import MHDFourCusp.TiltedLowWordDrift

/-! Trimming is harmless only when the trimmed samples are in genuinely
regular bands. The index may range over amplitudes, cut clocks, or
solutions; the collar constant is then uniform over that entire family. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology MeasureTheory Ordinary
open PressureRows (Chart Eigen Args)
open PressureEnergy (Box event)
open Recovery.Product (pulledScaledDensity)
open scoped ContDiff Topology

abbrev CollarPoint (b : Box) :=
  {v : Icc b.start b.stop × Cell b // b.weight v.2 < 1}

abbrev CollarSample {I : Type} (b : I → Box) := Σ i : I, CollarPoint (b i)

abbrev collarEvent {I : Type} (b : I → Box) (v : CollarSample b) : Point :=
  event v.2.1.1 v.2.1.2

/-- Transfer ordinary jets from the original Cauchy solution, using
only equality of physical germs at the sample of the matched chart. -/
theorem collar_jets_from_original
    {I : Type} (b : I → Box) (q : I → Chart) (F : I → Point → Point)
    (ε : I → ℝ) (old : I → Divergence.Field) (N : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hg : ∀ v : CollarSample b, (q v.1).u =ᶠ[𝓝 ((q v.1).graph (F v.1 (collarEvent b v)))]
      old v.1)
    (hs : ∀ v : CollarSample b, ContDiffAt ℝ ∞ (old v.1)
      ((q v.1).graph (F v.1 (collarEvent b v))))
    (hOld : ∀ v : CollarSample b, ∀ α : Word, α.length ≤ N →
      ‖jet α (Chart.normalizedState (ε v.1) (old v.1))
        ((q v.1).graph (F v.1 (collarEvent b v)))‖ ≤ A) :
    SmoothJetBound (fun v : CollarSample b => (q v.1).graph (F v.1 (collarEvent b v))) N
      (fun v => Chart.normalizedState (ε v.1) (q v.1).u) := by
  let p := fun v : CollarSample b => (q v.1).graph (F v.1 (collarEvent b v))
  have h : SmoothJetBound p N (fun v => Chart.normalizedState (ε v.1) (old v.1)) :=
    ⟨fun v => contDiffAt_const.smul ((hs v).sub contDiffAt_const),
      fun α hα => ⟨A,hA,fun v => hOld v α hα⟩⟩
  exact h.germ (fun v => (hg v).symm.mono fun _ hv => by simp only [Chart.normalizedState,hv])

/-- The collar term pays every positive word, including the top
inverse-spacing term. Its estimate never uses the core minimum. -/
theorem affine_uncut_mass_from_physical_jets {I : Type}
    (b : I → Box) (q : I → Chart) (t : I → Point →L[ℝ] ℝ)
    (d₀ : I → Point) (g : I → Point → ℝ) (ε : I → ℝ)
    {d : ℝ} {N : ℕ} {e : Eigen} {K : Set Args}
    (hN : 0 < N) (hd : 0 < d) (he : ∀ i, ε i ∈ Ioc 0 1)
    (hE : ∀ i, (q i).e = e.scaled (ε i)) (hK : IsCompact K)
    (hvector : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (m : I → ℝ → ℝ) :
    let F := fun i => affineClock (t i) (d₀ i) (g i)
    let x := collarEvent b
    (∀ i s, s ∈ Icc (b i).start (b i).stop → ∀ z : Cell (b i),
      ContDiffAt ℝ ∞ (F i) (event s z) ∧ Smooth (q i) (F i (event s z))) →
    (∀ v, (q v.1).args (F v.1 (x v)) ∈ K) →
    (∀ v, d ≤ (q v.1).normalLabel ((q v.1).graph (F v.1 (x v)))) →
    SmoothJetBound (fun v => (q v.1).graph (F v.1 (x v))) (N+1)
      (fun v => Chart.normalizedState (ε v.1) (q v.1).u) →
    PositiveJetBound x N (fun v => F v.1) →
    ∃ C ≥ (0:ℝ), ∀ i s, s ∈ Icc (b i).start (b i).stop → m i s ∈ Ioc 0 1 →
      let dens := pulledScaledDensity (q i) (F i) (ε i) N (m i s)
      let ν := Cusp.Cell.cellVolume (b i).lo (b i).hi
      Integrable (fun z : Cell (b i) => dens (event s z)) ν ∧
      (∫ z : Cell (b i), dens (event s z) ∂ν) ≤ (b i).mass dens s + ν.real univ * C := by
  intro F x hSmooth harg hfloor hPhysical hClock
  have hS (v : CollarSample b) : Smooth (q v.1) (F v.1 (x v)) :=
    (hSmooth v.1 v.2.1.1 v.2.1.1.property v.2.1.2).2
  obtain ⟨C,hC,hBound⟩ := affine_exterior_scaled_density
    (S := CollarSample b) (q := fun v => q v.1) (x := x) (ε := fun v => ε v.1)
    (e := e) (K := K) (N := N) (fun v => t v.1) (fun v => d₀ v.1) (fun v => g v.1)
    hN hd hK hvector (fun v => he v.1) (fun v => hE v.1) hS harg hfloor hPhysical hClock
  refine ⟨C,hC,fun i s hs hm => ?_⟩
  have hsmooth := hSmooth i s hs
  obtain ⟨hInt,hCut⟩ := affine_cut_density_integrable (b i) (q i) (F i) s (ε i) (m i s) N
    (fun z => (hsmooth z).1) (fun z => (hsmooth z).2)
  refine ⟨hInt,cut_scaled_energy_without_cutoff (b i) (q i) (F i) s (ε i) (m i s) C N
    hC hm.1 (fun z => (hsmooth z).2.valid.positive.le) hInt hCut (fun z hz => ?_)⟩
  let v : CollarSample b := ⟨i,⟨(⟨s,hs⟩,z),hz⟩⟩
  exact hBound v (m i s) hm

end MHDFourCusp.MHD.PressureWord.Top
