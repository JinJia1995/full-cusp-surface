import FullCuspRestartLimit
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A single limit filter on physical and pressure coordinate boxes

The common sets can be closed convex pieces, including an initial
trace or a last face. Bounds need only hold eventually. In particular
different pieces can enter the common domains at different indices.
The Lipschitz derivative gives a quadratic Taylor remainder that
survives passage to the limit even on a one-sided face.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Set Filter Topology
open scoped ContDiff

def filter : Ultrafilter ℕ := Ultrafilter.of atTop

theorem finer : (filter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

abbrev along := (filter : Filter ℕ)

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set X}

def value (f : ℕ → X → E) (x : X) := limUnder along fun i => f i x

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem chosen (f : ℕ → X → E) (x : X) {K : Set E}
    (hs : IsCompact K) (ha : ∀ᶠ i in along, f i x ∈ K) :
    value f x ∈ K ∧ Tendsto (fun i => f i x) along (𝓝 (value f x)) := by
  have hsub : ↑(filter.map (fun i => f i x)) ≤ 𝓟 K := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact ha
  obtain ⟨a,ha,hta⟩ := isCompact_iff_ultrafilter_le_nhds.mp hs _ hsub
  rw [Ultrafilter.coe_map] at hta
  change Tendsto (fun i => f i x) along (𝓝 a) at hta
  rw [value,hta.limUnder_eq]
  exact ⟨ha,hta⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem bounded [ProperSpace E] (f : ℕ → X → E) (x : X) {C : ℝ}
    (ha : ∀ᶠ i in along, ‖f i x‖ ≤ C) :
    Tendsto (fun i => f i x) along (𝓝 (value f x)) :=
  (chosen f x (isCompact_closedBall 0 C) (by simpa only [Metric.mem_closedBall,dist_zero_right])).2

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem lipschitz (f : ℕ → X → E) {C : ℝ}
    (ht : ∀ x ∈ s, Tendsto (fun i => f i x) along (𝓝 (value f x)))
    (hl : ∀ᶠ i in along, ∀ x ∈ s, ∀ y ∈ s, ‖f i y-f i x‖ ≤ C*‖y-x‖) :
    ContinuousOn (value f) s ∧
    ∀ x ∈ s, ∀ y ∈ s, ‖value f y-value f x‖ ≤ C*‖y-x‖ := by
  have bound (x) (hx : x ∈ s) (y) (hy : y ∈ s) :=
    le_of_tendsto ((ht y hy).sub (ht x hx)).norm (hl.mono (fun i hi => hi x hx y hy))
  refine ⟨?_,bound⟩
  intro x hx
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun y => C*‖y-x‖) (𝓝[s] x) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (continuousWithinAt_id.sub
      (show ContinuousWithinAt (fun _ : X => x) s x from continuousWithinAt_const)).norm
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono (bound x hx)) hz

theorem remainder {f : X → E} {D : X → X →L[ℝ] E} {C : ℝ} (hc : 0 ≤ C)
    (hs : Convex ℝ s) (hd : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x)
    (hl : ∀ x ∈ s, ∀ y ∈ s, ‖D y-D x‖ ≤ C*‖y-x‖)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y-f x-D x (y-x)‖ ≤ (C*‖y-x‖)*‖y-x‖ := by
  let A := s ∩ Metric.closedBall x ‖y-x‖
  have sub : A ⊆ s := inter_subset_left
  have ha : Convex ℝ A := hs.inter (convex_closedBall _ _)
  refine ha.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hd z (sub hz)).mono sub) (fun z hz => (hl x hx z (sub hz)).trans
      (mul_le_mul_of_nonneg_left ?_ hc)) ⟨hx,Metric.mem_closedBall_self (norm_nonneg _)⟩
      ⟨hy,by rw [Metric.mem_closedBall,dist_eq_norm]⟩
  exact (dist_eq_norm z x).symm.trans_le hz.2

theorem derivative (f : ℕ → X → E) (D : ℕ → X → X →L[ℝ] E)
    {C : ℝ} (hc : 0 ≤ C) (hs : Convex ℝ s)
    (ht : ∀ x ∈ s, Tendsto (fun i => f i x) along (𝓝 (value f x)))
    (hu : ∀ x ∈ s, Tendsto (fun i => D i x) along (𝓝 (value D x)))
    (hd : ∀ᶠ i in along, ∀ x ∈ s, HasFDerivWithinAt (f i) (D i x) s x)
    (hl : ∀ᶠ i in along, ∀ x ∈ s, ∀ y ∈ s, ‖D i y-D i x‖ ≤ C*‖y-x‖) :
    ContDiffOn ℝ 1 (value f) s ∧
    ∀ x ∈ s, HasFDerivWithinAt (value f) (value D x) s x := by
  have hv (x) (hx : x ∈ s) : HasFDerivWithinAt (value f) (value D x) s x := by
    rw [HasFDerivWithinAt,hasFDerivAtFilter_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro δ hδ
    have small : ∀ᶠ y in 𝓝[s] x, C*‖y-x‖ < δ := by
      have hz : Tendsto (fun y => C*‖y-x‖) (𝓝[s] x) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C)).mul (continuousWithinAt_id.sub
          (show ContinuousWithinAt (fun _ : X => x) s x from continuousWithinAt_const)).norm
      exact hz.eventually (gt_mem_nhds hδ)
    filter_upwards [eventually_mem_nhdsWithin,small] with y hy hh
    have lim := (((ht y hy).sub (ht x hx)).sub
      (((ContinuousLinearMap.apply ℝ E (y-x)).continuous.tendsto _).comp (hu x hx))).norm
    exact (le_of_tendsto lim ((hd.and hl).mono fun i hi =>
      remainder hc hs hi.1 hi.2 hx hy)).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))
  refine ⟨?_,hv⟩
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro x hx
  rw [insert_eq_of_mem hx]
  exact ⟨s,self_mem_nhdsWithin,by simp,value D,hv,contDiffOn_zero.mpr (lipschitz D hu hl).1⟩

theorem first [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (f : ℕ → X → E) (D : ℕ → X → X →L[ℝ] E) {C : ℝ}
    (hc : 0 ≤ C) (hs : Convex ℝ s)
    (hd : ∀ᶠ i in along, ∀ x ∈ s, HasFDerivWithinAt (f i) (D i x) s x)
    (hb : ∀ᶠ i in along, ∀ x ∈ s, ‖f i x‖ ≤ C ∧ ‖D i x‖ ≤ C)
    (hl : ∀ᶠ i in along, ∀ x ∈ s, ∀ y ∈ s, ‖D i y-D i x‖ ≤ C*‖y-x‖) :
    ContDiffOn ℝ 1 (value f) s ∧
    ∀ x ∈ s, HasFDerivWithinAt (value f) (value D x) s x ∧
      Tendsto (fun i => f i x) along (𝓝 (value f x)) ∧
      Tendsto (fun i => D i x) along (𝓝 (value D x)) := by
  have ht (x) (hx : x ∈ s) := bounded f x (hb.mono (fun i hi => (hi x hx).1))
  have hu (x) (hx : x ∈ s) := bounded D x (hb.mono (fun i hi => (hi x hx).2))
  obtain ⟨h,h'⟩ := derivative f D hc hs ht hu hd hl
  exact ⟨h,fun x hx => ⟨h' x hx,ht x hx,hu x hx⟩⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.first
