import FullCuspBoundary
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform control of the intrinsic propagation cone

Velocities have time component one. The last condition below is the
Hausdorff Lipschitz estimate written directly in terms of competing
velocities. Both orders of the two states are allowed.
-/
namespace Cusp.FullBoundary

open Set Filter Cartesian FullAtlas
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure RegularVelocity (Q : Problem n E) : Prop where
  compact : ∀ v ∈ Q.Ω, IsCompact (Q.B v)
  convex : ∀ v ∈ Q.Ω, Convex ℝ (Q.B v)
  time_eq : ∀ v ∈ Q.Ω, ∀ w ∈ Q.B v, time n w = 1
  regular : ∀ K : Set E, IsCompact K → K ⊆ Q.Ω → ∃ L : ℝ, 1 ≤ L ∧
    (∀ v ∈ K, ∀ w ∈ Q.B v, ‖w‖ ≤ L) ∧
    ∀ v ∈ K, ∀ u ∈ K, ∀ w ∈ Q.B v, ∃ z ∈ Q.B u, dist w z ≤ L * dist v u

variable {Q : Problem n E}

theorem Development.compact_lipschitz (d : Development Q) {K : Set (Space n)}
    (cp : IsCompact K) (safe : K ⊆ d.dom) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ K ×ˢ K, dist (d.sol p.1) (d.sol p.2) ≤ L * dist p.1 p.2 := by
  have half : Convex ℝ (world n) := by
    intro x hx y hy a b ha hb _
    change 0 ≤ time n _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  refine (cp.prod cp).induction_on (p := fun S => ∃ L : ℝ, 0 ≤ L ∧
    ∀ p ∈ S, dist (d.sol p.1) (d.sol p.2) ≤ L * dist p.1 p.2) ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, fun _ hi => False.elim hi⟩
  · rintro S T hST ⟨L,hL,est⟩
    exact ⟨L,hL,fun p hp => est p (hST hp)⟩
  · rintro S T ⟨C,hC,s⟩ ⟨D,_,t⟩
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    rintro p (hp | hp)
    · exact (s p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · exact (t p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ K at hx
    change y ∈ K at hy
    have dom := d.cont.mono safe
    by_cases he : x = y
    · subst y
      obtain ⟨L,U,hU,hlip⟩ := (d.smooth x (safe hx)).exists_lipschitzOnWith half
      have nh : U ∈ 𝓝[K] x := nhdsWithin_mono x (safe.trans d.nonneg) hU
      have both : U ×ˢ U ∈ 𝓝[K ×ˢ K] ((x,x) : Space n × Space n) := by
        rw [nhdsWithin_prod_eq]
        exact prod_mem_prod nh nh
      exact ⟨U ×ˢ U, both, L, L.coe_nonneg, fun p hp => hlip.dist_le_mul _ hp.1 _ hp.2⟩
    · let L := (dist (d.sol x) (d.sol y) + 1) / dist x y
      have hd := dist_pos.mpr he
      have hL : 0 ≤ L := div_nonneg (add_nonneg dist_nonneg zero_le_one) hd.le
      have hc : ContinuousOn (fun p : Space n × Space n =>
          L * dist p.1 p.2 - dist (d.sol p.1) (d.sol p.2)) (K ×ˢ K) :=
        by
          have left : ContinuousOn (d.sol ∘ Prod.fst) (K ×ˢ K) :=
            dom.comp continuous_fst.continuousOn (fun _ h => h.1)
          have right : ContinuousOn (d.sol ∘ Prod.snd) (K ×ˢ K) :=
            dom.comp continuous_snd.continuousOn (fun _ h => h.2)
          simp only [dist_eq_norm]
          exact (continuous_const.mul (continuous_fst.sub continuous_snd).norm).continuousOn.sub
            (left.sub right).norm
      have hp : 0 < L * dist x y - dist (d.sol x) (d.sol y) := by
        unfold L
        rw [div_mul_cancel₀ _ hd.ne',add_sub_cancel_left]
        exact zero_lt_one
      refine ⟨{p | 0 < L * dist p.1 p.2 - dist (d.sol p.1) (d.sol p.2)},
        hc (x,y) ⟨hx,hy⟩ (Ioi_mem_nhds hp), L, hL, ?_⟩
      exact fun _ h => (sub_pos.mp h).le

namespace RegularVelocity
variable (vel : RegularVelocity Q) (d : Development Q)
include vel

theorem region (K : Set (Space n)) (cp : IsCompact K) (safe : K ⊆ d.dom) :
    ∃ L : ℝ, 1 ≤ L ∧ (∀ p ∈ K, ∀ w ∈ Q.B (d.sol p), ‖w‖ ≤ L) ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ w ∈ Q.B (d.sol p),
        ∃ z ∈ Q.B (d.sol q), dist w z ≤ L * dist p q := by
  obtain ⟨M,hM,bound,lip⟩ := vel.regular (d.sol '' K)
    (cp.image_of_continuousOn (d.cont.mono safe)) (image_subset_iff.mpr (safe.trans d.safe))
  obtain ⟨L,_,sol⟩ := d.compact_lipschitz cp safe
  refine ⟨max M (M*L), hM.trans (le_max_left _ _), ?_, ?_⟩
  · intro p hp w hw
    exact (bound _ (mem_image_of_mem _ hp) w hw).trans (le_max_left _ _)
  intro p hp q hq w hw
  obtain ⟨z,hz,est⟩ := lip _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq) w hw
  refine ⟨z,hz,est.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (sol (p,q) ⟨hp,hq⟩) (zero_le_one.trans hM)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem local_control (p : Space n) (hp : p ∈ d.dom) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ q in 𝓝[d.dom] p, ∀ v ∈ Q.B (d.sol q),
      ‖v‖ ≤ L ∧ ∃ z ∈ Q.B (d.sol p), dist v z ≤ L * dist q p := by
  obtain ⟨r,hr,good⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (d.relative.mem_nhds (Or.inr hp))
  let K := Metric.closedBall p r ∩ world n
  have cp : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (time n).continuous)
  obtain ⟨L,hL,bound,lip⟩ := vel.region d K cp (fun _ h => omit_neg h.2 (good h.1))
  have hpk : p ∈ K := ⟨Metric.mem_closedBall_self hr.le,d.nonneg hp⟩
  refine ⟨L,zero_lt_one.trans_le hL,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds p hr),
    self_mem_nhdsWithin] with q hq hd v hv
  have hqk : q ∈ K := ⟨hq,d.nonneg hd⟩
  exact ⟨bound _ hqk v hv,lip _ hqk _ hpk v hv⟩

theorem bounded (p : Space n) (hp : p ∈ d.dom) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ q in 𝓝[d.dom] p, ∀ v ∈ Q.B (d.sol q), ‖v‖ ≤ L := by
  obtain ⟨L,hL,near⟩ := vel.local_control d p hp
  exact ⟨L,hL,near.mono fun _ h v hv => (h v hv).1⟩

theorem upper (p : Space n) (hp : p ∈ d.dom)
    (f : Space n →L[ℝ] ℝ) (c : ℝ) (hc : ∀ v ∈ Q.B (d.sol p), f v < c) :
    ∀ᶠ q in 𝓝[d.dom] p, ∀ v ∈ Q.B (d.sol q), f v ≤ c := by
  obtain ⟨L,hL,near⟩ := vel.local_control d p hp
  obtain ⟨r,hr,within⟩ := (vel.compact _ (d.safe hp)).exists_thickening_subset_open
    (isOpen_lt f.continuous (continuous_const (y := c))) (fun v hv => hc v hv)
  filter_upwards [near,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p (div_pos hr hL))]
    with q h hq v hv
  obtain ⟨z,hz,dist⟩ := (h v hv).2
  apply le_of_lt
  apply within
  exact Metric.mem_thickening_iff.mpr ⟨z,hz,dist.trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ hL).mp (Metric.mem_ball.mp hq))⟩

end RegularVelocity
end
end Cusp.FullBoundary

#print axioms Cusp.FullBoundary.RegularVelocity.region
#print axioms Cusp.FullBoundary.RegularVelocity.upper
