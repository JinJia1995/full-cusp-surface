import MHDFourCusp.MaterialC1Test

/-!
# Transport of the averaged physical divergence

The two normal derivatives in the flux cancellation are both on the
same test function. The field and its first derivatives are evaluated
at the same event in the physical tube.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.Divergence.Average
open MeasureTheory Filter Set Topology
open scoped ContDiff

def pair (p : Point) (r : ℝ) (f g : Scalar) : ℝ :=
  ∫ y in K, f y * g (sample p r y)

def moment (p : Point) (r : ℝ) (U : Field) : ℝ :=
  -r⁻¹ * ∑ i : Fin 3, pair p r (D (dx i) ψ) (field U (mag i))

variable {U : Field} {p : Point} {r : ℝ} {f g : Scalar}

theorem pair_sum {G : Fin 3 → Scalar} (hf : Continuous f)
    (reg : ∀ i, ∀ y ∈ K, ContinuousAt (G i) (sample p r y)) :
    pair p r f (fun z => ∑ i, G i z) = ∑ i, pair p r f (G i) := by
  simp only [pair,Finset.mul_sum]
  apply integral_finset_sum
  intro i _
  apply ContinuousOn.integrableOn_compact compact
  intro y hy
  exact (hf.continuousAt.mul ((reg i y hy).comp
    (sample_smooth p r).continuous.continuousAt)).continuousWithinAt

theorem pair_parts (hr : 0 < r) (e : Point)
    (hf : ContDiff ℝ 1 f) (supp : tsupport f ⊆ K)
    (reg : ∀ y ∈ K, ContDiffAt ℝ 1 g (sample p r y)) :
    pair p r f (D e g) = -r⁻¹ * pair p r (D e f) g := by
  have h : pair p r (D e f) g = -r * pair p r f (D e g) := local_parts p r e hf supp reg
  rw [h]
  field_simp

theorem field_regular {z : Point} (h : ContDiffAt ℝ 1 U z) (k : Slot) :
    ContDiffAt ℝ 1 (field U k) z :=
  (coord k).contDiff.contDiffAt.comp z h

theorem moment_eq (hr : 0 < r) (reg : ∀ y ∈ K, ContDiffAt ℝ 1 U (sample p r y)) :
    moment p r U = pair p r ψ (divB U) := by
  unfold moment divB
  rw [pair_sum (G := fun i => D (dx i) (field U (mag i))) test_smooth.continuous
    (fun i y hy => D_cont (field_regular (reg y hy) _) _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pair_parts hr _ (test_smooth.of_le (by decide))
    test_support (fun y hy => field_regular (reg y hy) _)).symm

theorem pair_swap (hr : 0 < r) (reg : ∀ y ∈ K, ContDiffAt ℝ 1 U (sample p r y))
    (a : State) (i j : Fin 3) :
    pair p r (D (dx i) ψ) (D (dx j) (frameFlux U a j i)) =
      -pair p r (D (dx j) ψ) (D (dx i) (frameFlux U a i j)) := by
  rw [pair_parts hr _ (dtest _) (dsupp _) (fun y hy => frame_regular (reg y hy) _ _ _),
      pair_parts hr (dx i) (dtest (dx j)) (dsupp _) (fun y hy => frame_regular (reg y hy) a i j)]
  have symm : D (dx j) (D (dx i) ψ) = D (dx i) (D (dx j) ψ) :=
    funext fun _ => D_comm test_smooth.contDiffAt _ _
  have anti : pair p r (D (dx i) (D (dx j) ψ)) (frameFlux U a j i) =
      -pair p r (D (dx i) (D (dx j) ψ)) (frameFlux U a i j) := by
    unfold pair
    simp_rw [frame_swap U a j i,mul_neg,integral_neg]
  rw [symm,anti]
  ring

theorem pair_cancel (hr : 0 < r) (reg : ∀ y ∈ K, ContDiffAt ℝ 1 U (sample p r y))
    (a : State) :
    (∑ i : Fin 3, pair p r (D (dx i) ψ)
      (fun z => ∑ j : Fin 3, D (dx j) (frameFlux U a j i) z)) = 0 := by
  let G := fun i j => pair p r (D (dx i) ψ) (D (dx j) (frameFlux U a j i))
  have expand (i) :
      pair p r (D (dx i) ψ) (fun z => ∑ j : Fin 3, D (dx j) (frameFlux U a j i) z) =
        ∑ j, G i j :=
    pair_sum (G := fun j => D (dx j) (frameFlux U a j i)) (dtest _).continuous
      (fun _ y hy => D_cont (frame_regular (reg y hy) _ _ _) _)
  have eq : (∑ i, ∑ j, G i j) = -(∑ i, ∑ j, G i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => pair_swap hr reg _ _ _
  simp only [expand]
  linarith only [eq]

end MHDFourCusp.MHD.Divergence.Average
end
#print axioms MHDFourCusp.MHD.Divergence.Average.pair_cancel
