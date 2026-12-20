import FullCuspCurveFTC
import FullCuspVelocity

/-!
# Stability of causal arcs under locally uniform limits

Each approximating derivative can be evaluated at a nearby spacetime
point, with a further small velocity error. This allows the velocity to
be frozen on each interval of a polygon. Uniform convergence and these
two errors are only tested on compact intervals in the open time range.

Bounds on a compact collar give absolute continuity up to the right
endpoint. For membership in the exact velocity cone, separate a putative
bad derivative from the compact convex section by a linear functional.
Local upper semicontinuity bounds increments of the approximants in that
direction. This passes to the limit, contradicting differentiability.
-/
namespace Cusp.FullBoundary
open Set Filter MeasureTheory Cartesian
open scoped Topology NNReal

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Problem n E} {d : Development P} {a b : ℝ} {γ : ℝ → Space n}

structure ApproxArc (d : Development P) (γ : ℝ → Space n) (a b ε : ℝ) : Prop where
  cont : ContinuousOn γ (Ioc a b)
  time_eq : ∀ t ∈ Ioc a b, time n (γ t) = t
  ac : LocAC γ a b
  speed : ∀ᵐ t : ℝ, t ∈ Ioo a b → ∃ q ∈ d.dom, dist q (γ t) ≤ ε ∧
    ∃ w ∈ P.B (d.sol q), dist (deriv γ t) w ≤ ε

namespace ApproxArc

theorem of_arc (h : Arc P.B d.sol γ a b) (live : MapsTo γ (Icc a b) d.dom)
    {ε : ℝ} (he : 0 ≤ ε) : ApproxArc d γ a b ε := by
  refine ⟨h.cont,h.time_eq,h.ac,?_⟩
  filter_upwards [h.speed] with t ht hmem
  exact ⟨_,live (Ioo_subset_Icc_self hmem),by rwa [dist_self],_,ht hmem,by rwa [dist_self]⟩

variable {r s ε M : ℝ}

theorem dist_le (h : ApproxArc d γ a b ε) (hr : a < r) (hrs : r ≤ s) (hs : s < b)
    (bound : ∀ t ∈ Icc r s, ∀ q ∈ d.dom, dist q (γ t) ≤ ε →
      ∀ w ∈ P.B (d.sol q), ‖w‖ ≤ M) :
    dist (γ s) (γ r) ≤ (M+ε) * (s-r) := by
  have der : ∀ᵐ t : ℝ, t ∈ uIoc r s → ‖deriv γ t‖ ≤ M+ε := by
    rw [uIoc_of_le hrs]
    filter_upwards [h.speed] with t ht hi
    obtain ⟨q,hq,dq,w,hw,dw⟩ := ht ⟨hr.trans hi.1,hi.2.trans_lt hs⟩
    have hM := bound t (Ioc_subset_Icc_self hi) q hq dq w hw
    rw [dist_eq_norm] at dw
    calc
      _ = ‖deriv γ t - w + w‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add dw hM).trans_eq (add_comm _ _))
  rw [dist_eq_norm,(h.ac r s hr hrs hs.le).2]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hrs)] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae der

theorem support (h : ApproxArc d γ a b ε) (hr : a < r) (hrs : r ≤ s) (hs : s < b)
    (f : Space n →L[ℝ] ℝ) (bound : ∀ t ∈ Icc r s, ∀ q ∈ d.dom, dist q (γ t) ≤ ε →
      ∀ w ∈ P.B (d.sol q), f w ≤ M) :
    f (γ s-γ r) ≤ (M+‖f‖*ε) * (s-r) := by
  obtain ⟨int,ac⟩ := h.ac r s hr hrs hs.le
  have hder : (fun t => f (deriv γ t)) ≤ᵐ[volume.restrict (Icc r s)]
      fun _ => M+‖f‖*ε := by
    rw [EventuallyLE,ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h.speed] with t ht hi
    obtain ⟨q,hq,dq,w,hw,dw⟩ := ht ⟨hr.trans_le hi.1,hi.2.trans_lt hs⟩
    have hM := bound t hi q hq dq w hw
    have hf := (f.le_opNorm (deriv γ t-w)).trans (mul_le_mul_of_nonneg_left
      (show ‖deriv γ t-w‖ ≤ ε by rwa [← dist_eq_norm]) (norm_nonneg _))
    rw [map_sub,Real.norm_eq_abs] at hf
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hf) |>.trans
      (add_le_add_right hM _)
  rw [ac,← f.intervalIntegral_comp_comm int]
  have intf : IntervalIntegrable (fun t => f (deriv γ t)) volume r s := by
    exact ⟨f.integrable_comp int.1, f.integrable_comp int.2⟩
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (s-r)] using
    intervalIntegral.integral_mono_ae_restrict hrs intf intervalIntegrable_const hder

end ApproxArc


variable {ι : Type*} {Λ : Filter ι} {γi : ι → ℝ → Space n}

/-- Both accuracy and convergence are only required on interior compact intervals. -/
structure ArcApproximation (d : Development P) (γ : ℝ → Space n) (a b : ℝ)
    (γi : ι → ℝ → Space n) (Λ : Filter ι) : Prop where
  cont : ContinuousOn γ (Ioc a b)
  live : MapsTo γ (Ioc a b) d.dom
  pieces : ∀ r s, a < r → r < s → s < b →
    TendstoUniformlyOn γi γ Λ (Icc r s) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in Λ, ApproxArc d (γi i) r s ε

namespace ArcApproximation

variable (h : ArcApproximation d γ a b γi Λ)

include h

theorem from_left {t : ℝ} (ht : t ∈ Ioc a b) :
    Tendsto γ (𝓝[<] t) (𝓝 (γ t)) := by
  apply (h.cont t ht).tendsto.mono_left
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsLT ht.1) (fun _ hu => ⟨hu.1,hu.2.le.trans ht.2⟩)))

variable [NeBot Λ]

theorem normalized (hab : a < b) : ∀ t ∈ Ioc a b, time n (γ t) = t := by
  have interior : ∀ t ∈ Ioo a b, time n (γ t) = t := by
    intro t ht
    obtain ⟨r,har,hrt⟩ := exists_between ht.1
    obtain ⟨s,hts,hsb⟩ := exists_between ht.2
    obtain ⟨conv,close⟩ := h.pieces r s har (hrt.trans hts) hsb
    exact tendsto_nhds_unique ((time n).continuous.continuousAt.tendsto.comp
      (conv.tendsto_at ⟨hrt.le,hts.le⟩)) (tendsto_const_nhds.congr'
      ((close 1 one_pos).mono fun _ arc => (arc.time_eq t ⟨hrt,hts.le⟩).symm))
  rintro t ⟨hat,htb⟩
  rcases htb.eq_or_lt with rfl|ht
  · exact tendsto_nhds_unique ((time n).continuous.continuousAt.tendsto.comp
      (h.from_left ⟨hab,le_rfl⟩)) ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (eventually_of_mem (Ioo_mem_nhdsLT hab)
          fun u hu => (interior u hu).symm))
  · exact interior _ ⟨hat,ht⟩

theorem lipschitz (vel : RegularVelocity P) {r : ℝ} (hr : a < r) :
    ∃ L : ℝ≥0, LipschitzOnWith L γ (Icc r b) := by
  let K := γ '' Icc r b
  have sub : Icc r b ⊆ Ioc a b := fun _ ht => ⟨hr.trans_le ht.1,ht.2⟩
  have cp : IsCompact K := isCompact_Icc.image_of_continuousOn (h.cont.mono sub)
  have live : K ⊆ d.dom := image_subset_iff.mpr (h.live.mono_left sub)
  obtain ⟨δ,hδ,good⟩ := cp.exists_cthickening_subset_open d.relative (fun _ hp => Or.inr (live hp))
  let S := Metric.cthickening δ K ∩ world n
  have safe : S ⊆ d.dom := fun _ hp => omit_neg hp.2 (good hp.1)
  have cS : IsCompact S := cp.cthickening.inter_right
    (isClosed_le continuous_const (time n).continuous)
  obtain ⟨M,hM,bound,_⟩ := vel.region d S cS safe
  let ε := δ/2
  have he : 0 < ε := half_pos hδ
  have local_est : ∀ u v, r ≤ u → u < v → v < b → dist (γ v) (γ u) ≤ (M+ε)*(v-u) := by
    intro u v hu huv hv
    obtain ⟨p,ap,pu⟩ := exists_between (hr.trans_le hu)
    obtain ⟨q,vq,qb⟩ := exists_between hv
    obtain ⟨conv,close⟩ := h.pieces p q ap (pu.trans (huv.trans vq)) qb
    apply le_of_tendsto ((conv.tendsto_at ⟨(pu.trans huv).le,vq.le⟩).dist
      (conv.tendsto_at ⟨pu.le,(huv.trans vq).le⟩))
    filter_upwards [close ε he,Metric.tendstoUniformlyOn_iff.mp conv ε he] with i arc near
    apply arc.dist_le pu huv.le vq
    intro t ht z hz dz
    apply bound z
    refine ⟨Metric.mem_cthickening_of_dist_le z (γ t) _ _
      (mem_image_of_mem _ ⟨hu.trans ht.1,ht.2.trans hv.le⟩) ?_,d.nonneg hz⟩
    have dd := near t ⟨pu.le.trans ht.1,ht.2.trans vq.le⟩
    rw [dist_comm] at dd
    exact (dist_triangle _ (γi i t) _).trans
      ((add_le_add dz dd.le).trans_eq (add_halves _))
  have ordered : ∀ u ∈ Icc r b, ∀ v ∈ Icc r b, u ≤ v →
      dist (γ v) (γ u) ≤ (M+ε)*dist v u := by
    intro u hu v hv huv
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr huv)]
    rcases huv.eq_or_lt with rfl|lt
    · simp
    apply le_of_tendsto_of_tendsto ((h.from_left (sub hv)).dist tendsto_const_nhds)
      (tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds))
    filter_upwards [Ioo_mem_nhdsLT lt] with t ht
    exact local_est u t hu.1 ht.1 (ht.2.trans_le hv.2)
  refine ⟨⟨M+ε,add_nonneg (zero_le_one.trans hM) he.le⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu v hv
  rcases le_total v u with l|l
  · exact ordered v hv u hu l
  · rw [dist_comm,dist_comm u]
    exact ordered u hu v hv l


theorem differentiable (vel : RegularVelocity P) :
    ∀ᵐ t : ℝ, t ∈ Ioo a b → DifferentiableAt ℝ γ t := by
  have count : ∀ᵐ t : ℝ, ∀ q : ℚ, a < (q:ℝ) → t ∈ Ioo (q:ℝ) b →
      DifferentiableAt ℝ γ t := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : a < (q:ℝ)
    · obtain ⟨L,lip⟩ := h.lipschitz vel hq
      filter_upwards [lip.ae_differentiableWithinAt_of_mem_real] with t ht _ hi
      exact (ht (Ioo_subset_Icc_self hi)).differentiableAt (Icc_mem_nhds hi.1 hi.2)
    · exact Eventually.of_forall fun _ ht => (hq ht).elim
  filter_upwards [count] with t ht hi
  obtain ⟨q,ha,hq⟩ := exists_rat_btwn hi.1
  exact ht q ha ⟨hq,hi.2⟩

theorem derivative_mem (vel : RegularVelocity P) {t : ℝ}
    (ht : t ∈ Ioo a b) (diff : DifferentiableAt ℝ γ t) :
    deriv γ t ∈ P.B (d.sol (γ t)) := by
  have hp := h.live (show t ∈ Ioc a b from ⟨ht.1,ht.2.le⟩)
  by_contra hbad
  obtain ⟨f,c,on,lt⟩ := geometric_hahn_banach_closed_point
    (vel.convex _ (d.safe hp)) (vel.compact _ (d.safe hp)).isClosed hbad
  obtain ⟨δ,hδ,upper⟩ := Metric.mem_nhdsWithin_iff.mp
    (vel.upper d (γ t) hp f c on)
  have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, c + ‖f‖*ε < f (deriv γ t) := by
    have m : Continuous (fun ε : ℝ => c+‖f‖*ε) := continuous_const.add
      (continuous_const.mul continuous_id)
    exact m.continuousWithinAt.eventually (gt_mem_nhds (by simpa))
  obtain ⟨ε,lt',he,h3⟩ := (near.and (show ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ε ∈ Ioo 0 (δ/3) from Ioo_mem_nhdsGT (by positivity))).exists
  have cg := (h.cont.continuousAt (Ioc_mem_nhds ht.1 ht.2))
  obtain ⟨η,hη,close⟩ := Metric.continuousAt_iff.mp cg ε he
  obtain ⟨r,har,hrt⟩ := exists_between ht.1
  obtain ⟨s,hts,hsb⟩ := exists_between ht.2
  obtain ⟨conv,approx⟩ := h.pieces r s har (hrt.trans hts) hsb
  apply (not_le_of_lt lt')
  have hd := f.hasFDerivAt.comp_hasDerivAt t diff.hasDerivAt
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (show 𝓝[>] t ≤ 𝓝[≠] t from nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)))
  filter_upwards [Ioo_mem_nhdsGT hts,Ioo_mem_nhdsGT (lt_add_of_pos_right t hη)]
    with u hu huη
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hu.1),Function.comp_apply,Function.comp_apply,
    ← map_sub]
  apply le_of_tendsto (f.continuous.continuousAt.tendsto.comp
    ((conv.tendsto_at ⟨(hrt.trans hu.1).le,hu.2.le⟩).sub
      (conv.tendsto_at ⟨hrt.le,hts.le⟩)))
  filter_upwards [approx ε he,Metric.tendstoUniformlyOn_iff.mp conv ε he] with i arc cl
  apply arc.support hrt hu.1.le hu.2 f
  intro v hv q hq hdist
  apply upper
  refine ⟨Metric.mem_ball.mpr ?_,hq⟩
  have ds := cl v ⟨hrt.le.trans hv.1,hv.2.trans hu.2.le⟩
  rw [dist_comm] at ds
  have dd : dist (γ v) (γ t) < ε := close (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
    linarith only [hv.2,huη.2])
  linarith only [dist_triangle q (γi i v) (γ t),
    dist_triangle (γi i v) (γ v) (γ t),hdist,ds,dd,h3]

theorem arc (vel : RegularVelocity P) (hab : a < b) : Arc P.B d.sol γ a b := by
  refine ⟨h.cont,h.normalized hab,?_,?_⟩
  · intro r s hr hrs hs
    obtain ⟨L,lip⟩ := h.lipschitz vel hr
    exact lipschitz_integral_on (lip.mono (Icc_subset_Icc_right hs)) hrs
  · filter_upwards [h.differentiable vel] with t dt ht
    exact h.derivative_mem vel ht (dt ht)

end ArcApproximation

variable [NeBot Λ]

theorem arc_limit_approx (vel : RegularVelocity P) (d : Development P)
    {a b : ℝ} {γ : ℝ → Space n} {γi : ι → ℝ → Space n}
    (hab : a < b) (cont : ContinuousOn γ (Ioc a b)) (live : MapsTo γ (Ioc a b) d.dom)
    (pieces : ∀ r s, a < r → r < s → s < b →
      TendstoUniformlyOn γi γ Λ (Icc r s) ∧ ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in Λ, ApproxArc d (γi i) r s ε) :
    Arc P.B d.sol γ a b :=
  ArcApproximation.arc ⟨cont,live,pieces⟩ vel hab

theorem arc_limit (vel : RegularVelocity P) (d : Development P)
    {a b : ℝ} {γ : ℝ → Space n} {γi : ι → ℝ → Space n}
    (hab : a < b) (cont : ContinuousOn γ (Ioc a b)) (live : MapsTo γ (Ioc a b) d.dom)
    (pieces : ∀ r s, a < r → r < s → s < b →
      TendstoUniformlyOn γi γ Λ (Icc r s) ∧ ∀ᶠ i in Λ,
        Arc P.B d.sol (γi i) r s ∧ MapsTo (γi i) (Icc r s) d.dom) :
    Arc P.B d.sol γ a b := by
  apply arc_limit_approx (Λ := Λ) (γi := γi) vel d hab cont live
  intro r s hr hrs hs
  obtain ⟨conv,good⟩ := pieces r s hr hrs hs
  exact ⟨conv,fun _ he => good.mono fun _ h => ApproxArc.of_arc h.1 h.2 he.le⟩

end Cusp.FullBoundary
#print axioms Cusp.FullBoundary.arc_limit_approx
#print axioms Cusp.FullBoundary.arc_limit

