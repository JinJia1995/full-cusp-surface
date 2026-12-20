import BranchSystem
import CartesianSystem

/-!
# Recovering the full first derivative on a time slab

The physical equation determines the time column from the state and the
spatial columns. On a compact set of states and a bounded set of spatial
columns this reconstruction is uniformly continuous in operator norm.
The slab itself may be unbounded.
-/

namespace Cusp.Cartesian
open Set Filter
open scoped ContDiff
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E}

def slabColumn (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (p : E × (Fin (n+1) → E)) : Index n → E
  | none => -(A p.1 (p.2 0) + ∑ i, D i p.1 (p.2 i.succ))
  | some j => p.2 j

def slabDifferential (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (p : E × (Fin (n+1) → E)) : Space n →L[ℝ] E :=
  ∑ j : Index n, (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).smulRight (slabColumn A D p j)

theorem slabDifferential_eq {U : Space n → E} {x : Space n} (h : equation A D U x) :
    slabDifferential A D (U x, fun j => fderiv ℝ U x (e (some j))) = fderiv ℝ U x := by
  have col (j : Index n) :
      slabColumn A D (U x, fun k => fderiv ℝ U x (e (some k))) j = fderiv ℝ U x (e j) := by
    cases j with
    | some j => rfl
    | none =>
      unfold equation at h
      rw [add_assoc] at h
      exact (eq_neg_of_add_eq_zero_left h).symm
  apply ContinuousLinearMap.ext
  intro v
  have hv : (∑ j, v j • e j) = v := by
    simpa only [e, ← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single v
  simp only [slabDifferential, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, col, ← map_smul, ← map_sum, hv]

theorem slabDifferential_cont (sys : Branch.Symmetric A D B Ω)
    (p : E × (Fin (n+1) → E)) (hp : p.1 ∈ Ω) :
    ContinuousAt (slabDifferential A D) p := by
  have coord (j : Fin (n+1)) : ContDiffAt ℝ ∞ (fun z : E × (Fin (n+1) → E) => z.2 j) p :=
    (ContinuousLinearMap.proj j : (Fin (n+1) → E) →L[ℝ] E).contDiff.contDiffAt.comp p contDiffAt_snd
  have col (j : Index n) : ContDiffAt ℝ ∞ (fun z => slabColumn A D z j) p := by
    cases j with
    | some j => exact coord j
    | none =>
      exact (((sys.longitudinal p.1 hp).comp p contDiffAt_fst |>.clm_apply (coord 0)).add
        (ContDiffAt.sum fun i _ =>
          ((sys.transverse i p.1 hp).comp p contDiffAt_fst).clm_apply (coord i.succ))).neg
  suffices ContDiffAt ℝ ∞ (slabDifferential A D) p from this.continuousAt
  unfold slabDifferential
  apply ContDiffAt.sum
  intro j _
  exact ((ContinuousLinearMap.smulRightL ℝ (Space n) E)
    (ContinuousLinearMap.proj j)).contDiff.contDiffAt.comp p (col j)

/-- Uniform Cauchy convergence of the state and the spatial derivatives
gives uniform Cauchy convergence of the full derivative on the same set. -/
theorem slab_jets [FiniteDimensional ℝ E]
    (sys : Branch.Symmetric A D B Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (W : ℕ → Space n → E) (S : Set (Space n))
    (reg : ∀ᶠ i in atTop, ∀ x ∈ S, W i x ∈ H ∧ DifferentiableAt ℝ (W i) x ∧ equation A D (W i) x)
    (zero : UniformCauchySeqOn W atTop S)
    (space : ∀ j : Fin (n+1), UniformCauchySeqOn
      (fun i x => fderiv ℝ (W i) x (e (some j))) atTop S)
    (bound : ∃ L : ℝ, ∀ᶠ i in atTop, ∀ x ∈ S, ∀ j : Fin (n+1),
      ‖fderiv ℝ (W i) x (e (some j))‖ ≤ L) :
    UniformCauchySeqOn (fun i => fderiv ℝ (W i)) atTop S := by
  obtain ⟨L,hL⟩ := bound
  let K := H ×ˢ Metric.closedBall (0 : Fin (n+1) → E) L
  let J (i : ℕ) (x : Space n) := (W i x, fun j => fderiv ℝ (W i) x (e (some j)))
  have hK : IsCompact K := compact.prod (isCompact_closedBall _ _)
  have uc : UniformContinuousOn (slabDifferential A D) K :=
    hK.uniformContinuousOn_of_continuous fun p hp =>
      (slabDifferential_cont sys p (safe hp.1)).continuousWithinAt
  have good : ∀ᶠ i in atTop, ∀ x ∈ S,
      J i x ∈ K ∧ slabDifferential A D (J i x) = fderiv ℝ (W i) x := by
    filter_upwards [reg,hL] with i hi hbi
    intro x hx
    refine ⟨⟨(hi x hx).1, ?_⟩, slabDifferential_eq (hi x hx).2.2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonempty _).mpr (hbi x hx)
  intro u hu
  obtain ⟨ε,hε,sub⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨δ,hδ,step⟩ := Metric.uniformContinuousOn_iff.mp uc ε hε
  have cols : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop, ∀ j : Fin (n+1), ∀ x ∈ S,
      dist ((J q.1 x).2 j) ((J q.2 x).2 j) < δ :=
    eventually_all.mpr fun j => space j _ (Metric.dist_mem_uniformity hδ)
  filter_upwards [good.prod_mk good,zero _ (Metric.dist_mem_uniformity hδ),cols] with q hq hz hs
  intro x hx
  obtain ⟨hm,em⟩ := hq.1 x hx
  obtain ⟨hn,en⟩ := hq.2 x hx
  apply sub
  rw [← em,← en]
  apply step _ hm _ hn
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hz x hx, (dist_pi_lt_iff hδ).mpr fun j => hs j x hx⟩

end
end Cusp.Cartesian
