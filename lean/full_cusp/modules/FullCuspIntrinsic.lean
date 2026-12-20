import FullCuspVelocity
import EntryLipschitz
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The physical propagation cone

Every nonzero vector can be rescaled to unit norm in the Rayleigh quotient.
On compact sets of states, smoothness on the resulting compact product
gives a common Lipschitz estimate. Convex combinations preserve this
estimate. Carathéodory's theorem keeps the number of terms bounded, hence
the whole hull is compact without taking its closure.
-/

namespace Cusp.FullBoundary
open Set Filter Cartesian FullAtlas
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : Problem n V} {M : V → LocalEnergy.Form V}

theorem compact_hull {S : Set (Space n)} (cp : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp cp
  let N := Module.finrank ℝ (Space n) + 2
  let T := fun m : Fin N => (stdSimplex ℝ (Fin m.val)) × (Fin m.val → S)
  let F (m : Fin N) (q : T m) := ∑ i : Fin m.val, q.1.val i • (q.2 i).val
  have eq : convexHull ℝ S = ⋃ m : Fin N, Set.range (F m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,fi,z,w,hz,ind,hw,total,eq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      letI : Fintype ι := fi
      have small : Fintype.card ι ≤ Module.finrank ℝ (Space n) + 1 :=
        ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
      let m : Fin N := ⟨Fintype.card ι,Nat.lt_succ_of_le small⟩
      let e : Fin m.val ≃ ι := (Fintype.equivFin ι).symm
      have wt : (fun i => w (e i)) ∈ stdSimplex ℝ (Fin m.val) :=
        ⟨fun i => (hw _).le,(e.sum_comp w).trans total⟩
      refine mem_iUnion.mpr ⟨m,⟨⟨_,wt⟩,fun i => ⟨z (e i),hz (mem_range_self _)⟩⟩,?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans eq
    · intro hx
      obtain ⟨m,⟨w,z⟩,rfl⟩ := mem_iUnion.mp hx
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => w.property.1 i) w.property.2
        (fun i _ => subset_convexHull ℝ _ (z i).property)
  rw [eq]
  refine isCompact_iUnion fun m => isCompact_range (f := F m) ?_
  unfold F T
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

theorem ray_rescale (v z : V) {c : ℝ} (hc : c ≠ 0) :
    ray Q M v (c • z) = ray Q M v z := by
  unfold ray
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [mul_div_mul_left _ _ hc,mul_div_mul_left _ _ hc]

theorem propagation_sphere (v : V) :
    propagation Q M v = convexHull ℝ (ray Q M v '' Metric.sphere (0:V) 1) := by
  unfold propagation
  congr 1
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hn := norm_ne_zero_iff.mpr (show z ≠ 0 from hz)
    exact ⟨‖z‖⁻¹ • z,by simp [Metric.mem_sphere,norm_smul,hn],
      ray_rescale v z (inv_ne_zero hn)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,fun h => by simp [h,Metric.mem_sphere] at hz,rfl⟩

theorem ray_regular (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    {p : V × V} (hv : p.1 ∈ Q.Ω) (hz : p.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun x : V × V => ray Q M x.1 x.2) p := by
  have form := (sys.metric p.1 hv).comp p contDiffAt_fst
  have pos := sys.positive _ hv p.2 hz
  unfold ray
  apply contDiffAt_const.add
  apply ContDiffAt.sum
  intro j _
  have coeff : ContDiffAt ℝ 1 (coef Q j) p.1 := by
    cases j using Fin.cases with
    | zero => exact (sys.longitudinal _ hv).of_le (by simp)
    | succ i => exact (sys.transverse i _ hv).of_le (by simp)
  have vec := (coeff.comp p contDiffAt_fst).clm_apply contDiffAt_snd
  exact (((form.clm_apply vec).clm_apply contDiffAt_snd).div
    ((form.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd) pos.ne').smul contDiffAt_const

theorem propagation_time {v : V} {w : Space n} (hw : w ∈ propagation Q M v) :
    time n w = 1 := by
  have cv : Convex ℝ {w : Space n | time n w = 1} := by
    intro a ha b hb t s _ _ ts
    change time n a = 1 at ha
    change time n b = 1 at hb
    change time n _ = _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ha,hb,mul_one,mul_one,ts]
  apply convexHull_min _ cv hw
  rintro _ ⟨z,_,rfl⟩
  simp [ray,Cartesian.e,Cartesian.time,Finset.sum_apply]

/-- Convex combinations of rays with frozen parameters remain admissible
for all states. Each such choice is smooth locally and has a common
Lipschitz bound on a prescribed compact set. -/
theorem frozen_velocity (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    {K : Set V} {L : ℝ}
    (ray_lip : ∀ v ∈ K, ∀ u ∈ K, ∀ z ∈ Metric.sphere (0:V) 1,
      dist (ray Q M v z) (ray Q M u z) ≤ L * dist v u)
    {v : V} {w : Space n} (hw : w ∈ propagation Q M v) :
    ∃ F : V → Space n, F v = w ∧
      (∀ u, F u ∈ propagation Q M u) ∧
      (∀ u ∈ Q.Ω, ContDiffAt ℝ 1 F u) ∧
      ∀ u ∈ K, ∀ p ∈ K, dist (F u) (F p) ≤ L * dist u p := by
  let S := {w : Space n | ∃ F : V → Space n, F v = w ∧
    (∀ u, F u ∈ propagation Q M u) ∧
    (∀ u ∈ Q.Ω, ContDiffAt ℝ 1 F u) ∧
    ∀ u ∈ K, ∀ p ∈ K, dist (F u) (F p) ≤ L * dist u p}
  have cv : Convex ℝ S := by
    rintro a ⟨F,rfl,hF,sF,lF⟩ b ⟨G,rfl,hG,sG,lG⟩ t s ht hs hts
    refine ⟨fun p => t • F p + s • G p,rfl,?_,?_,?_⟩
    · exact fun u => (convex_convexHull ℝ _) (hF u) (hG u) ht hs hts
    · exact fun u hu => (contDiffAt_const.smul (sF u hu)).add
        (contDiffAt_const.smul (sG u hu))
    intro u hu p hp
    rw [dist_eq_norm,add_sub_add_comm,← smul_sub,← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
      abs_of_nonneg hs,← dist_eq_norm,← dist_eq_norm]
    refine (add_le_add (mul_le_mul_of_nonneg_left (lF _ hu _ hp) ht)
      (mul_le_mul_of_nonneg_left (lG _ hu _ hp) hs)).trans ?_
    rw [← add_mul,hts,one_mul]
  rw [propagation_sphere] at hw
  apply convexHull_min _ cv hw
  rintro _ ⟨z,hz,rfl⟩
  have hn : z ≠ 0 := fun h => by simp [h,Metric.mem_sphere] at hz
  refine ⟨fun u => ray Q M u z,rfl,fun u => subset_convexHull ℝ _ ⟨z,hn,rfl⟩,?_,
    fun u hu p hp => ray_lip _ hu _ hp _ hz⟩
  intro u hu
  have line : ContDiffAt ℝ 1 (fun u : V => (u,z)) u := contDiffAt_id.prodMk contDiffAt_const
  have smooth := (ray_regular sys (p := (u,z)) hu hn).comp u line
  exact smooth

variable [FiniteDimensional ℝ V]

theorem intrinsic_regular (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (intrinsic : ∀ v ∈ Q.Ω, Q.B v = propagation Q M v) : RegularVelocity Q := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    rw [intrinsic _ hv,propagation_sphere]
    apply compact_hull
    apply (isCompact_sphere (0:V) 1).image_of_continuousOn
    intro z hz
    have hn : z ≠ 0 := fun h => by simp [h,Metric.mem_sphere] at hz
    exact (ray_regular sys (p := (v,z)) hv hn).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id) |>.continuousWithinAt
  · intro v hv
    rw [intrinsic _ hv]
    exact convex_convexHull ℝ _
  · intro v hv w hw
    rw [intrinsic _ hv] at hw
    exact propagation_time hw
  intro K cp safe
  obtain ⟨ν,hν,speed⟩ := fixed_speed sys cp safe
  have bound := contains_propagation sys safe hν speed
  let R := fun p : V × V => ray Q M p.1 p.2
  obtain ⟨L,_,lip⟩ := Entry.compact_lipschitz (w := R)
    (cp.prod (isCompact_sphere (0:V) 1)) (by
      intro p hp
      apply ray_regular sys (safe hp.1)
      intro e
      have hz := hp.2
      simp [e,Metric.mem_sphere] at hz)
  have rays : ∀ v ∈ K, ∀ u ∈ K, ∀ z ∈ Metric.sphere (0:V) 1,
      dist (ray Q M v z) (ray Q M u z) ≤ L * dist v u := by
    intro v hv u hu z hz
    simpa [R,Prod.dist_eq,max_eq_left dist_nonneg] using lip ((v,z),(u,z)) ⟨⟨hv,hz⟩,hu,hz⟩
  refine ⟨max ν L,hν.trans (le_max_left _ _),?_,?_⟩
  · intro v hv w hw
    rw [intrinsic _ (safe hv)] at hw
    exact (show ‖w‖ ≤ ν from bound _ hv hw).trans (le_max_left _ _)
  intro v hv u hu w hw
  rw [intrinsic _ (safe hv)] at hw
  obtain ⟨F,rfl,admissible,_,estimate⟩ := frozen_velocity sys rays hw
  rw [intrinsic _ (safe hu)]
  exact ⟨F u,admissible _,(estimate _ hv _ hu).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩

end
end Cusp.FullBoundary

#print axioms Cusp.FullBoundary.intrinsic_regular
