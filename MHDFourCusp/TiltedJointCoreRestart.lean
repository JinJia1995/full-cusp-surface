import MHDFourCusp.TiltedJointPackedLast
import MHDFourCusp.TiltedJointDensity
import MHDFourCusp.TiltedMinimumBudget
import MHDFourCusp.TiltedBufferedCoreEnergy

/-!
# The actual old-core energy on a family of buffered cuts

The cut family can sample arbitrary times of the half-open tilted
prefix, with repetitions. We use the minimum of the whole pressure
cell at each such time, not its lower bound, in the paid density.
Only positivity uses the lower bound. Neither the order-zero values
nor an additional integral estimate are required of the caller.
-/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3500000
noncomputable section
namespace MHDFourCusp.MHD
open Cusp Set Filter Topology MeasureTheory
open PressureWord (Point Index state Smooth)
open PressureWord.Top (Cell cutMinimum cutLevel)
open PressureWord.Top.Joint (Cut PaidSlice)
open PressureWord.Ordinary.CoreTrace (clockMap clockMap_smooth)
open PressureWord.Recovery.Product (pulledScaledDensity pulledPositionJet)
open PressureRows (Axis dy db)
open Divergence (dt)
open scoped ContDiff

/-- Equality on the four basis vectors identifies the entire time
functional. This is needed for *all* the derivatives in the density. -/
theorem PressureWord.Top.Joint.Cut.time_eq {k : Cut}
    (ht : k.t dt = 1) (hb : k.t db = 0) (hy : ∀ j : Axis, k.t (dy j) = 0) :
    k.t = Cartesian.time 2 := by
  have eq (j : Index) : k.t (Cartesian.e j) = Cartesian.time 2 (Cartesian.e j) := by
    cases j with
    | none => exact ht.trans (by simp [Cartesian.time,Cartesian.e])
    | some j =>
      have h : k.t (Cartesian.e (some j)) = 0 := by
        cases j using Fin.cases with
        | zero => exact hb
        | succ j => exact hy j
      exact h.trans (by simp [Cartesian.time,Cartesian.e])
  apply ContinuousLinearMap.ext
  intro z
  have hz : (∑ j : Index, z j • (Cartesian.e j : Point)) = z := by
    funext j
    simp [Finset.sum_apply,Cartesian.e,Pi.single_apply,mul_ite]
  rw [← hz,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,eq]

namespace GraphVector.BufferedCoreSection
open FullBoundary
variable {I : Type} {datum : Cauchy.Datum} {u : Development (Cauchy.problem Ω datum)}
  {B : PressureEnergy.Box} {R : I → Space → ℝ} {l r W ρ D₀ m M : ℝ}
  {k : Cut} {T ε E : ℝ}

/-- Assemble the input of the buffered restart with its original
geometry unchanged. The state bound is furnished by attachment to
the physical solution; the position bound is the central band itself. -/
def oldCoreEnergy_of_paid (G : BufferedCoreSection u B R l r W ρ D₀ m M)
    (hm : 0 < m) (hw : B.lo 0 < B.hi 0) (hn : 16 ≤ k.N)
    (ht : k.t dt = 1) (hb : k.t db = 0) (hy : ∀ j : Axis, k.t (dy j) = 0)
    (hq : ∀ i, G.q i = k.q) (ha : ∀ i, k.d₀ = G.a i • dt) (hg : ∀ i, G.g i = k.g)
    (hs : ∀ i, G.s i ∈ Ico 0 T)
    (near : ∀ s ∈ Ico 0 T, ∀ z : Cell B, ∀ᶠ y in 𝓝 (PressureEnergy.event s z), Smooth k.q (k.F y))
    (paid : ∀ s ∈ Ico 0 T,
      PaidSlice B.lo B.hi (Cartesian.spatial 2) Cartesian.e none (state k.q ∘ k.F)
        (pulledPositionJet k.q k.F) k.N ε E s) :
    OldCoreEnergy G.coreGeometry k.N
      (fun p => cutMinimum B (k.q.J ∘ k.F) (G.s p.val.1)) (fun _ => ε) (max E 0) := by
  have hF (i : I) : clockMap (G.a i) (G.g i) = k.F := by
    rw [hg i,Cut.F,PressureWord.Top.Joint.Cut.time_eq ht hb hy,ha i]
    rfl
  have hj (i : I) (v : Cell B) : m ≤ cutLevel B (k.q.J ∘ k.F) (G.s i) v := by
    have h := (G.spacing i v).1
    rw [hq i,hF i] at h
    exact h
  have hmass (i : I) :
      let d := fun v : Cell B => pulledScaledDensity (G.q i) (clockMap (G.a i) (G.g i)) ε
        k.N (cutMinimum B (k.q.J ∘ k.F) (G.s i)) (PressureEnergy.event (G.s i) v)
      Integrable d (Cusp.Cell.cellVolume B.lo B.hi) ∧
        (∫ v, d v ∂Cusp.Cell.cellVolume B.lo B.hi) ≤ E := by
    rw [hq i,hF i]
    exact paid _ (hs i)
  let U (i : I) := interior {x | Smooth (G.q i) (clockMap (G.a i) (G.g i) x)}
  have smooth (i : I) {x : Point} (hx : x ∈ U i) :
      Smooth (G.q i) (clockMap (G.a i) (G.g i) x) :=
    show x ∈ {y | Smooth (G.q i) (clockMap (G.a i) (G.g i) y)} from interior_subset hx
  refine {
    width := hw
    order := hn
    nonneg := le_max_right _ _
    posWeight := ?_
    spacingNonneg := fun p v => (G.chart p.val.1 v).valid.positive.le
    near := fun p => U p.val.1
    openNear := fun _ => isOpen_interior
    cutNear := ?_
    stateSmooth := fun p x hx => ((smooth p.val.1 hx).packed.comp x
      (clockMap_smooth _ (G.gSmooth p.val.1)).contDiffAt).contDiffWithinAt
    positionSmooth := fun p x hx => ((smooth p.val.1 hx).graph.comp x
      (clockMap_smooth _ (G.gSmooth p.val.1)).contDiffAt).contDiffWithinAt
    integrable := fun p => (hmass p.val.1).1
    density := fun p => (hmass p.val.1).2.trans (le_max_left _ _)
    stateValue := ?_
    positionValue := ?_ }
  · intro p
    apply hm.trans_le
    apply le_csInf
    · exact ⟨_,p.val.2,rfl⟩
    · rintro _ ⟨v,rfl⟩
      exact hj _ v
  · intro p v
    change PressureEnergy.event (G.s p.val.1) v ∈ U p.val.1
    unfold U
    rw [hq,hF]
    exact mem_interior_iff_mem_nhds.mpr (near _ (hs _) v)
  · refine ⟨|ρ| + ‖rest‖,by positivity,?_⟩
    intro p
    let i := p.val.1
    let z := p.val.2
    let x := clockMap (G.a i) (G.g i) (PressureEnergy.event (G.s i) z)
    obtain ⟨_,hball,heq⟩ := G.reaches i z
    change (G.q i).u =ᶠ[𝓝 ((G.q i).graph x)] u.sol at heq
    change ‖(G.q i).u ((G.q i).graph x)‖ ≤ _
    rw [heq.self_of_nhds]
    have h := Metric.mem_closedBall.mp hball
    rw [dist_eq_norm] at h
    simpa only [sub_add_cancel] using
      (norm_add_le (u.sol ((G.q i).graph x) - rest) rest).trans
        (add_le_add (h.trans (le_abs_self _)) le_rfl)
  · refine ⟨|l+W| + |r-W|,by positivity,?_⟩
    intro p
    change ‖G.physicalX p.val.1 p.val.2‖ ≤ _
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [p.property.1,neg_le_abs (l+W),abs_nonneg (r-W)],
      by linarith only [p.property.2,le_abs_self (r-W),abs_nonneg (l+W)]⟩

end GraphVector.BufferedCoreSection
end MHDFourCusp.MHD
end

#print axioms MHDFourCusp.MHD.GraphVector.BufferedCoreSection.oldCoreEnergy_of_paid
