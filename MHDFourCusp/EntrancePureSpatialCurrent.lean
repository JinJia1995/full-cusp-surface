import MHDFourCusp.EntranceOffTimeCurrent
import MHDFourCusp.EntranceSpatialNativeDerivative

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Axis D dy)
open scoped ContDiff

/-- The noncentral purely spatial columns of the actual singleton
separate into the normal column and the two transverse columns.
The central commutation and the off-time clock part are kept apart. -/
theorem entrance_pure_spatial_fine_current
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
    let X := fineTestMap (Top.c q p)
    let S := Finset.univ.erase (none : Index)
    let e := fun i j : Index => g x • (-(α.count i : ℝ) •
      X (step i P x (Pi.single j (pulledStateJet q F (j :: α.erase i) x))))
    g x • X (-(∑ i ∈ S, α.count i • step i O x (spatialMask (W i)))) =
      ∑ i ∈ S, (e i normalIndex + ∑ k : Axis, e i (sideIndex k)) := by
  intro F p z P O W X S e
  have hw (i j : Index) : W i j = pulledStateJet q F (j :: α.erase i) x := by
    change jet (α.erase i) (gradient z) x j = jet (j :: α.erase i) z x
    rw [jet_gradient hz,jet_cons]
  have hmask (ξ : Grad Q) :
      spatialMask ξ = Pi.single normalIndex (ξ normalIndex) +
        ∑ k : Axis, Pi.single (sideIndex k) (ξ (sideIndex k)) := by
    funext j
    cases j with
    | none => simp [spatialMask,normalIndex,sideIndex,Fin.sum_univ_two,Pi.single_apply]
    | some j =>
      fin_cases j <;>
        simp [spatialMask,normalIndex,sideIndex,Fin.sum_univ_two,Pi.single_apply,Pi.add_apply]
  have hmap (i : Index) :
      X (step i O x (spatialMask (W i))) =
        X (step i P x (Pi.single normalIndex (pulledStateJet q F (normalIndex :: α.erase i) x))) +
          ∑ k : Axis, X (step i P x (Pi.single (sideIndex k) (pulledStateJet q F (sideIndex k :: α.erase i) x))) := by
    rw [← entrance_spatial_only_step q t d₀ g x i (spatialMask (W i)) (by simp [spatialMask]) hs hz hg hn ha]
    rw [hmask]
    simp only [map_add,map_sum,hw] <;> rfl
  rw [map_neg,map_sum,smul_neg,Finset.smul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul,hmap,← Nat.cast_smul_eq_nsmul ℝ]
  simp only [e,neg_smul,smul_add,Finset.smul_sum,smul_neg,neg_add,Finset.sum_neg_distrib]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_pure_spatial_fine_current
