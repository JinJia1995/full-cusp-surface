import FriedrichsRepoRhsSupLimit
import FriedrichsRepoPointwiseTime
import FriedrichsSpatialJetLimit
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Filter
open scoped ContDiff NNReal Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem repo_limit_pointwise_time
    (hr : 0 < r) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume) (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (F : ℝ) (hF : 0 ≤ F) (hFb : ∀ β, β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ F)
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j y, ‖A j y‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (U : ℕ → ℝ → L2Cylinder p q E) (u : ℕ → ℝ → Cylinder3 p q → E)
    (W : ℕ → List (Fin 3) → ℝ → L2Cylinder p q E)
    {τ : ℝ} (hτ : 0 < τ)
    (hU : ∀ i t, t ∈ Ioo (-τ) τ → HasDerivAt (U i) (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U i t)) t)
    (hu : ∀ i t, t ∈ Ioo (-τ) τ → ContDiff ℝ ∞ (u i t ∘ cover3))
    (hue : ∀ i t, t ∈ Ioo (-τ) τ → (⇑(U i t) : Cylinder3 p q → E) =ᵐ[volume] u i t)
    (hW : ∀ i t, t ∈ Ioo (-τ) τ → ∀ β, β.length ≤ 6 →
      (⇑(W i β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β (u i t))
    (T : ℝ) (hT : 0 ≤ T) (hB : ∀ i t, t ∈ Ioo (-τ) τ → ∀ β, β.length ≤ 6 → ‖W i β t‖^2 ≤ T)
    (P : List (Fin 3) → ℝ × Cylinder3 p q → E)
    (hP : ∀ β, β.length ≤ 1 → TendstoUniformlyOn
      (fun i (z : ℝ × Cylinder3 p q) => cylinderJet ax β (u i z.1) z.2)
      (P β) atTop (Ioo (-τ) τ ×ˢ univ)) :
    ∀ t ∈ Ioo (-τ) τ, ∀ x, HasDerivAt (fun s => f x + P [] (s,x))
      (-(∑ j : Fin 3, A j (f x + P [] (t,x)) (cylinderJet ax [j] f x + P [j] (t,x)))) t := by
  let s := Ioo (-τ) τ
  have hR := repo_approximate_point_transport_limit s hr hp hq f hfs F hF hFb A K L hA hK hAs
    U u hu hue W hW T hT hB P hP
  intro t ht x
  let G := fun (w : ℝ) => ∑ j : Fin 3, A j (f x + P [] (w,x)) (cylinderJet ax [j] f x + P [j] (w,x))
  let GN := fun i w => coveredKernel (Cusp.Cartesian.kernel hr i) (repoTransportSource hr i f A (U i w)) x
  have hGN : TendstoUniformlyOn (fun i w => -GN i w) (fun w => -G w) atTop s := by
    rw [Metric.tendstoUniformlyOn_iff] at hR ⊢
    intro ε hε
    filter_upwards [hR ε hε] with i hi w hw
    simpa only [dist_neg_neg] using hi (w,x) ⟨hw,mem_univ _⟩
  have h0 (w : ℝ) (hw : w ∈ s) : Tendsto (fun i => u i w x) atTop (𝓝 (P [] (w,x))) := by
    have hh := (hP [] (by simp)).tendsto_at (show (w,x) ∈ s ×ˢ univ from ⟨hw,mem_univ _⟩)
    have he (v : Cylinder3 p q → E) : cylinderJet ax [] v = v :=
      funext fun x => congrArg v (cover3_cylinderSection x)
    simpa only [he] using hh
  have hd := hasDerivAt_of_tendstoUniformlyOn (s := s) isOpen_Ioo hGN
    (Eventually.of_forall (fun i w hw => repo_actual_pointwise_time hr i hp hq f hf hfs
      A K L hA hK b hb (U i) (u i) hτ (hU i) (hu i) (hue i) w hw x)) h0 ht
  simpa only [zero_add] using (hasDerivAt_const t (f x)).add hd

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem repo_limit_jets_continuous
    (s : Set ℝ) (hs : IsOpen s) (u : ℕ → ℝ → Cylinder3 p q → E)
    (W : ℕ → List (Fin 3) → ℝ → L2Cylinder p q E)
    (hU : ∀ i t, t ∈ s → ContDiff ℝ ∞ (u i t ∘ cover3))
    (hW : ∀ i t, t ∈ s → ∀ β,
      (⇑(W i β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β (u i t))
    (hC : ∀ i β, ContinuousOn (W i β) s)
    (P : List (Fin 3) → ℝ × Cylinder3 p q → E)
    (hP : ∀ β, TendstoUniformlyOn
      (fun i (z : ℝ × Cylinder3 p q) => cylinderJet ax β (u i z.1) z.2)
      (P β) atTop (s ×ˢ univ)) :
    ∀ β, ContinuousOn (P β) (s ×ˢ univ) := by
  intro β
  exact (hP β).continuousOn (Eventually.of_forall (fun i =>
    cylinderJet_joint_continuous_on s hs (u i) (W i) (hU i) β
      (fun t ht d _ => hW i t ht (β++d)) (fun d _ => hC i (β++d))))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_limit_pointwise_time
#print axioms Cusp.LocalConstruction.repo_limit_jets_continuous
