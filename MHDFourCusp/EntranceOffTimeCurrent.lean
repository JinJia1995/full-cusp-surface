import MHDFourCusp.EntranceSpatialOffTime
import MHDFourCusp.EntranceOffTimeInterceptActual
import MHDFourCusp.EntranceFineSourceSplit

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Axis D dy)
open scoped ContDiff

/-- In the actual commuted equation, remove the purely spatial
part of the other singleton. Its remaining fine tested work is
precisely the signed sum of the physical off-time columns. -/
theorem entrance_clock_other_fine_current
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word)
    (hs : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ j : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let P := entrancePressureOperator q t d₀ g
    let O := operator q.e ∘ z
    let W := fun i : Index => jet (α.erase i) (gradient z) x
    let X := frozenFineCLM (Top.c q p)
    let S := Finset.univ.erase (none : Index)
    let sp := α.count none • step none O x (spatialMask (W none)) +
      ∑ i ∈ S, α.count i • step i O x (spatialMask (W i))
    let e := fun i : Index => g x • (-(α.count i : ℝ) •
      X (fine (step i P x (Pi.single none (pulledStateJet q F (none :: α.erase i) x)))))
    g x • X (fine (sp - clockOther α P z x)) = ∑ i ∈ S, e i := by
  intro F p z P O W X S sp e
  have hmask (i : Index) :
      timeMask (W i) = Pi.single none (pulledStateJet q F (none :: α.erase i) x) := by
    unfold timeMask W pulledStateJet
    rw [commute_gradient hz, jet_cons, commute hz]
    rfl
  have hsplit := entrance_clock_other_spatial_split q t d₀ g x α hs hz hg hn ha
  change clockOther α P z x = α.count none • step none O x (spatialMask (W none)) +
    ∑ i ∈ S, α.count i • (step i O x (spatialMask (W i)) + step i P x (timeMask (W i))) at hsplit
  have honly :
      sp - clockOther α P z x = -(∑ i ∈ S, α.count i • step i P x (timeMask (W i))) := by
    rw [hsplit]
    simp only [nsmul_add, Finset.sum_add_distrib]
    dsimp only [sp]
    abel
  rw [honly, map_neg, map_neg, map_sum, map_sum, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hmask]
  simp only [e, map_nsmul, smul_neg, neg_smul]
  rw [Nat.cast_smul_eq_nsmul]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_clock_other_fine_current
