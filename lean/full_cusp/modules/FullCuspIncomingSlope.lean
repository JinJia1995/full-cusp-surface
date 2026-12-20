import FullCuspCurveLimit

/-!
# A left secant velocity at every point of a causal curve

A derivative need not exist at the chosen point. A bounded sequence of
incoming secants has a cluster value, and every such value lies in the
closed convex velocity section there. This is sufficient to move a
contact point in the distance comparison.
-/
namespace Cusp.FullBoundary
open Set Filter MeasureTheory Cartesian
open scoped Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Problem n E} {d : Development Q} {a b r : ℝ} {γ : ℝ → Space n}

private theorem before (arc : Arc Q.B d.sol γ a b)
    (live : MapsTo γ (Ioc a b) d.dom) (hr : r ∈ Ioc a b)
    {P : Space n → Prop} (hn : ∀ᶠ q in 𝓝[d.dom] (γ r), P q) :
    ∃ ρ : ℝ, 0 < ρ ∧ a < r-ρ ∧ ∀ t ∈ Icc (r-ρ) r, P (γ t) := by
  have cg : Tendsto γ (𝓝[Ioc a b] r) (𝓝[d.dom] (γ r)) :=
    tendsto_nhdsWithin_iff.mpr ⟨arc.cont r hr, eventually_mem_set.mpr
      (mem_of_superset self_mem_nhdsWithin live)⟩
  obtain ⟨δ,hδ,upper⟩ := Metric.mem_nhdsWithin_iff.mp (cg.eventually hn)
  obtain ⟨ρ,hρ,sm⟩ := exists_between (lt_min hδ (sub_pos.mpr hr.1))
  have lo : a < r-ρ := lt_sub_comm.mp (lt_min_iff.mp sm).2
  refine ⟨ρ,hρ,lo,?_⟩
  intro t ht
  apply upper
  refine ⟨?_,lo.trans_le ht.1,ht.2.trans hr.2⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
  linarith only [ht.1,(lt_min_iff.mp sm).1]

theorem Arc.incoming_slope (arc : Arc Q.B d.sol γ a b) (vel : RegularVelocity Q)
    (live : MapsTo γ (Ioc a b) d.dom) (hr : r ∈ Ioc a b) :
    ∃ w ∈ Q.B (d.sol (γ r)),
      MapClusterPt w (𝓝[>] (0:ℝ)) (fun h => h⁻¹ • (γ r - γ (r-h))) := by
  let v := fun h : ℝ => h⁻¹ • (γ r - γ (r-h))
  obtain ⟨M,_,reg⟩ := vel.bounded d (γ r) (live hr)
  obtain ⟨ρ,hρ,lo,bd⟩ := before arc live hr reg
  have avoid : ∀ᵐ t : ℝ, t ≠ b := by
    rw [ae_iff]
    simpa only [not_ne_iff] using (measure_singleton (μ := volume) b)
  have bounded : ∀ᶠ h in 𝓝[>] (0:ℝ), v h ∈ Metric.closedBall 0 M := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with h hh
    have ha : a < r-h := lo.trans (sub_lt_sub_left hh.2 _)
    have hl : r-h ≤ r := sub_le_self _ hh.1.le
    have der : ∀ᵐ t : ℝ, t ∈ uIoc (r-h) r → ‖deriv γ t‖ ≤ M := by
      rw [uIoc_of_le hl]
      filter_upwards [avoid,arc.speed] with t ht hv hi
      exact bd t ⟨(sub_le_sub_left hh.2.le _).trans hi.1.le,hi.2⟩ _
        (hv ⟨ha.trans hi.1,(hi.2.trans hr.2).lt_of_ne ht⟩)
    have le := intervalIntegral.norm_integral_le_of_norm_le_const_ae der
    rw [sub_sub_cancel,abs_of_pos hh.1] at le
    rw [Metric.mem_closedBall,dist_zero_right]
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh.1),
      inv_mul_le_iff₀ hh.1,mul_comm, (arc.ac _ _ ha hl hr.2).2]
    exact le
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:Space n) M).exists_mapClusterPt_of_frequently bounded.frequently
  refine ⟨w,?_,hw⟩
  by_contra bad
  obtain ⟨f,c,on,lt⟩ := geometric_hahn_banach_closed_point
    (vel.convex _ (d.safe (live hr))) (vel.compact _ (d.safe (live hr))).isClosed bad
  obtain ⟨η,hη,low,upper⟩ := before arc live hr (vel.upper d _ (live hr) f c on)
  obtain ⟨h,hit,hh⟩ := ((hw.frequently (f.continuous.continuousAt.eventually
    (lt_mem_nhds lt))).and_eventually
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 η from Ioo_mem_nhdsGT hη)).exists
  have ha : a < r-h := low.trans (sub_lt_sub_left hh.2 _)
  have hl : r-h ≤ r := sub_le_self _ hh.1.le
  obtain ⟨int,ac⟩ := arc.ac _ _ ha hl hr.2
  have hder : (fun t => f (deriv γ t)) ≤ᵐ[volume.restrict (Icc (r-h) r)]
      fun _ => c := by
    rw [EventuallyLE,ae_restrict_iff' measurableSet_Icc]
    filter_upwards [avoid,arc.speed] with t ht hv hi
    exact upper t ⟨(sub_le_sub_left hh.2.le _).trans hi.1,hi.2⟩ _
      (hv ⟨ha.trans_le hi.1,(hi.2.trans hr.2).lt_of_ne ht⟩)
  have intf : IntervalIntegrable (fun t => f (deriv γ t)) volume (r-h) r :=
    ⟨f.integrable_comp int.1,f.integrable_comp int.2⟩
  have est := intervalIntegral.integral_mono_ae_restrict hl intf intervalIntegrable_const hder
  rw [intervalIntegral.integral_const,sub_sub_cancel,smul_eq_mul] at est
  change c < f (h⁻¹ • (γ r - γ (r-h))) at hit
  rw [map_smul,smul_eq_mul,ac,← f.intervalIntegral_comp_comm int,lt_inv_mul_iff₀ hh.1] at hit
  exact (not_lt_of_ge est) hit

end Cusp.FullBoundary
#print axioms Cusp.FullBoundary.Arc.incoming_slope

