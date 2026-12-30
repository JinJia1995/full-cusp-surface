import MHDFourCusp.FixedTimeBridge

/-!
# Removing the state-space restriction from the spacing bound

The comparison on a small rest-state ball first improves its radius.
To reach an arbitrary event, truncate by its past cone and keep a thin
positive layer at the initial slice. The improved estimate on that
truncation passes to the tip by continuity. Cone induction removes the
ball condition and the speed bound from the final theorem.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD MHD.Linearized
open PlaneRays (α X Background Entrance)
open PlaneFlow (Below Point Slope)
open scoped ContDiff

variable {F : ℝ → PlaneRays.Profile} {K : Set State} {T S : ℝ → ℝ} {U : PlaneRays.Profile}
variable {T₀ ε τ A δ η γ D r L q : ℝ} {i : Family} {z : Point}

/-- A regular development truncated by a positive spacelike top.
There is no bound here on the range of the state or its derivatives. -/
structure Regular (T : ℝ → ℝ) (U : PlaneRays.Profile) (ε : ℝ) : Prop where
  slope : Slope T
  datum : Entry.Datum T U ε
  physical : ∀ p, Below T p → PlaneEquations.SolutionAt 1 U p
  smooth : ∀ p, Below T p → ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ U y

theorem Regular.restrict (h : Regular T U ε) (hs : Slope S)
    (hp : ∀ x, 0 < S x) (hsub : ∀ x, S x ≤ T x) : Regular S U ε :=
  ⟨hs,⟨hp,h.datum.initial⟩,fun p h₁ => h.physical p ⟨h₁.1,h₁.2.trans_le (hsub _)⟩,
    fun p h₁ => h.smooth p ⟨h₁.1,h₁.2.trans_le (hsub _)⟩⟩

theorem Regular.background (h : Regular T U ε) (hb : ∀ i, ∀ u ∈ K, |eigenvalue i u| < 2)
    (hk : ∀ z, Below T z → U z ∈ K) : Background T U 1 K :=
  ⟨h.slope,h.physical,h.smooth,hk,fun i z hz => hb i _ (hk z hz)⟩

/-- The comparison uses the rays of the zero-amplitude solution only. -/
theorem Regular.tail (h : Regular T U ε) (f : Regional.FixedTime F T₀)
    (hz : Below T z) (ht : z.1 < T₀) (hx : 1 + 2*z.1 ≤ |z.2|) : U z = rest := by
  have h₀ := f.solution.self_of_nhds.1
  have hi (x : ℝ) (hy : (0,x) ∈ PlaneFlow.cone z) : earlyField F 0 (0,x) = U (0,x) := by
    have h₁ : |x-z.2| ≤ 2*(z.1-0) := hy.2
    have h₃ := abs_sub_le z.2 x 0
    rw [sub_zero,sub_zero,abs_sub_comm z.2 x] at h₃
    have h₂ : 1 ≤ |x| := by linarith
    rw [h.datum.initial]
    simp [earlyField, Scaled.physical, data, profile_outside h₂]
  have he := h₀.agree_of_physical h.slope h.physical ⟨hz.1,ht⟩ hz hi
  simpa [earlyField, Scaled.physical] using he.symm

theorem Regular.thin_layer (h : Regular T U ε) (f : Regional.FixedTime F T₀)
    (hr : 0 < r) (hi : ∀ x, ‖data ε x - rest‖ < r) :
    ∃ q > (0:ℝ), ∀ z, Below T z → z.1 < q → ‖U z - rest‖ < r := by
  let V := {p : Point | ‖U p - rest‖ < r}
  have hs : {(0:ℝ)} ×ˢ Icc (-3:ℝ) 3 ⊆ interior V := by
    rintro ⟨s,x⟩ ⟨hs,_⟩
    change s = 0 at hs
    subst s
    have hc := ((h.physical _ (h.datum.below x)).diff.continuousAt.sub
      (continuousAt_const (y := rest))).norm
    have h₁ : ‖U (0,x) - rest‖ < r := by rw [h.datum.initial]; exact hi _
    exact mem_interior_iff_mem_nhds.mpr (hc.tendsto.eventually (gt_mem_nhds h₁))
  obtain ⟨u,v,hu,_,hu₀,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hs
  obtain ⟨d,hd,hdu⟩ := (nhds_basis_Ioo_pos (0:ℝ)).mem_iff.mp
    (hu.mem_nhds (hu₀ (mem_singleton _)))
  refine ⟨min d (min T₀ 1), lt_min hd (lt_min f.pos zero_lt_one),?_⟩
  intro z hz ht
  obtain ⟨h₁,h₂,h₃⟩ := (show z.1 < d ∧ z.1 < T₀ ∧ z.1 < 1 by simpa [lt_min_iff] using ht)
  by_cases hx : |z.2| ≤ 3
  · exact (show z ∈ V from interior_subset (hsub ⟨hdu ⟨by linarith [hz.1],by linarith⟩,hv (abs_le.mp hx)⟩))
  · rw [h.tail f hz h₂ (by linarith),sub_self,norm_zero]
    exact hr

/-- Cut a graph at a cone with a positive floor. -/
def truncate (T : ℝ → ℝ) (z : Point) (q x : ℝ) :=
  min (T x) (max q (z.1 - |x - z.2|/2))

theorem truncate_slope (h : Slope T) (z : Point) (q : ℝ) : Slope (truncate T z q) := by
  intro x y
  unfold truncate
  rw [sub_le_iff_le_add,add_min]
  refine le_min (le_trans (min_le_left _ _) (sub_le_iff_le_add.mp (h x y))) ?_
  refine (min_le_right _ _).trans (max_le ?_ ?_)
  · exact le_add_of_nonneg_of_le (by positivity) (le_max_left _ _)
  · have h₁ := le_max_right q (z.1 - |y-z.2|/2)
    have h₂ := abs_sub_le y x z.2
    rw [abs_sub_comm y x] at h₂
    linarith

theorem Regular.truncate (h : Regular T U ε) (z : Point) (hq : 0 < q) :
    Regular (Regional.truncate T z q) U ε :=
  h.restrict (truncate_slope h.slope _ _)
    (fun x => lt_min (h.datum.positive x) (hq.trans_le (le_max_left _ _)))
    (fun _ => min_le_left _ _)

theorem truncate_past {y : Point} (hy : Below (truncate T z q) y) :
    Below T y ∧ (y.1 < q ∨ (y ∈ Bootstrap.past 0 z ∧ y.1 < z.1)) := by
  have h₁ := lt_min_iff.mp hy.2
  refine ⟨⟨hy.1,h₁.1⟩,?_⟩
  rcases lt_max_iff.mp h₁.2 with h|h
  · exact Or.inl h
  have ht : y.1 < z.1 := by linarith [abs_nonneg (y.2-z.2)]
  exact Or.inr ⟨⟨⟨⟨hy.1,ht.le⟩,by linarith⟩,hy.1⟩,ht⟩

theorem truncate_tip (hz : Below T z) (h₀ : 0 < z.1) {f : Point → ℝ}
    (hc : ContinuousAt f z) (h : ∀ p, Below (truncate T z q) p → p.1 < z.1 → f p ≤ r) :
    f z ≤ r := by
  have hm : z.1 ∈ closure (Ico 0 z.1) := by
    rw [closure_Ico h₀.ne]
    exact right_mem_Icc.mpr h₀.le
  have hd : ContinuousAt (fun s => f (s,z.2)) z.1 :=
    hc.comp (f := fun s => (s,z.2)) (continuousAt_id.prodMk continuousAt_const)
  apply le_of_not_gt
  intro hn
  obtain ⟨s,hs,hs'⟩ := mem_closure_iff_nhds.mp hm _ (hd.tendsto.eventually (lt_mem_nhds hn))
  change r < f (s,z.2) at hs
  apply not_le_of_gt hs
  refine h (s,z.2) ⟨hs'.1,lt_min (hs'.2.trans hz.2) ?_⟩ hs'.2
  simp only [sub_self,abs_zero,zero_div,sub_zero]
  exact hs'.2.trans_le (le_max_right _ _)

/-- The quantitative bootstrap improves a fixed state ball on every
regular piece of a graph up to the requested time scale. -/
theorem smaller_ball (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : Entry.radius δ 3 < A) (hr : 0 < r) (hl : 0 ≤ L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Background T U 1 K → Entry.Datum T U ε →
      ∀ z, Below T z → z.1 ≤ L/ε → ‖U z-rest‖ ≤ r/2 := by
  obtain ⟨M,hM⟩ := Entry.initial 0
  obtain ⟨C,hC⟩ := Entry.costs 0 hc ho
  obtain ⟨G,hG⟩ := StrongEstimate.compact_coeff hc ho
  obtain ⟨R,G',I,B,H,C',_,_,_,_,_,_,_,hb⟩ :=
    Entry.regional_from_data 0 (n := 3) (by decide) hc ho e ha hl
  have hsmall (D : ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), D * ε < r/2 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using half_pos hr))
  filter_upwards [Entry.small_window hM hC e.time_pos,hb,
    hsmall (StrongEstimate.total G*(2*M)*τ + M),
    hsmall (StrongEstimate.stateCost G' I B L A δ)] with ε he hf h₁ h₂
  intro T U bg d z hz ht
  rcases le_total z.1 τ with early | late
  · exact ((he _ _ _ bg d).state hG hz early).trans h₁.le
  · exact (hf _ _ _ bg d z hz late
      ((sub_le_self _ e.time_pos.le).trans ht)).stateBound.trans h₂.le

theorem control (f : Regional.FixedTime F T₀) (hr : 0 < r)
    (ho : Metric.closedBall rest r ⊆ oblique)
    (hb : ∀ i, ∀ u ∈ Metric.closedBall rest r, |eigenvalue i u| < 2)
    (e : Entrance (Metric.closedBall rest r) τ A δ)
    (ha : Entry.radius δ 3 < A) (hl : 0 ≤ L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Regular T U ε →
      ∀ z, Below T z → z.1 ≤ L/ε → U z ∈ Metric.ball rest r := by
  obtain ⟨M,hM⟩ := Entry.initial 0
  have hsmall : ∀ᶠ ε in 𝓝 (0:ℝ), ε * M < r :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [smaller_ball (isCompact_closedBall _ _) ho e ha hr hl,
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hsmall] with ε he hε hs
  intro T U h z hz ht
  have hi (x : ℝ) : ‖data ε x - rest‖ < r := by
    rw [data,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hM.state x) (le_of_lt hε)).trans_lt hs
  obtain ⟨q,hq,h₀⟩ := h.thin_layer f hr hi
  rw [Metric.mem_ball,dist_eq_norm]
  apply Bootstrap.cone_induction le_rfl hz.1 (fun y => ‖U y - rest‖ < r)
  · intro y hy hh
    have hd := (h.physical _ (hz.cone_subset h.slope hy.1)).diff
    exact (hd.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const hh
  · intro y hy past
    have hy' : Below T y := hz.cone_subset h.slope hy.1
    rcases lt_or_ge y.1 q with hlo | hhi
    · exact h₀ _ hy' hlo
    have cut := h.truncate y hq
    have hk : ∀ p, Below (truncate T y q) p → U p ∈ Metric.closedBall rest r := by
      intro p hp
      rw [Metric.mem_closedBall,dist_eq_norm]
      obtain ⟨hp',hstep⟩ := truncate_past hp
      rcases hstep with hlt | ⟨hpast,hbefore⟩
      · exact (h₀ p hp' hlt).le
      · exact (past p hpast hbefore).le
    have hh := he _ _ (cut.background hb hk) cut.datum
    have hcont := ((h.physical _ hy').diff.continuousAt.sub (continuousAt_const (y := rest))).norm
    exact (truncate_tip (q := q) hy' (hq.trans_le hhi) hcont
      (fun p hp hp' => hh p hp (hp'.le.trans (hy.1.1.2.trans ht)))).trans_lt (half_lt_self hr)

theorem Regular.cap (h : Regular T U ε) (hq : 0 < q) :
    Regular (fun x => min (T x) q) U ε := by
  refine h.restrict ?_ (fun x => lt_min (h.datum.positive x) hq) (fun _ => min_le_left _ _)
  intro x y
  rw [sub_le_iff_le_add,add_min]
  exact le_min (le_trans (min_le_left _ _) (sub_le_iff_le_add.mp (h.slope x y)))
    ((min_le_right _ _).trans (le_add_of_nonneg_left (by positivity)))

open Family

/-- On every regular truncation with the original datum, all four
spacings admit the same lower bound γ ε below the earlier graph.
No state ball, speed bound, entry estimates or chart matching are
hypotheses. The solution need only exist up to the point being tested. -/
theorem regular_truncations (ha : 17 < A) (ht : 4*A < τ) (hη : 0 < η) :
    ∃ w γ D : ℝ, 0 < w ∧ 0 < γ ∧ 0 < D ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ roof : ℝ → ℝ, EarlierGraph ε η w roof ∧
        ∀ T U, Regular T U ε →
        ∀ z, Below T z → z.1 ≤ roof z.2 → Protected U z τ A ε η γ D := by
  obtain ⟨r,hr,ho,hb,hg⟩ := PlaneRays.rest_neighborhood
  have hτ : 0 < τ := by linarith
  have he : Entrance (Metric.closedBall rest r) τ A (1/2) :=
    ⟨hg,by linarith,by norm_num,by linarith⟩
  have hw : Entry.radius (1/2) 3 < A := by norm_num [Entry.radius]; exact ha
  obtain ⟨F,hf⟩ := fixed_time (show 0 < τ+1 by linarith)
  obtain ⟨w,g,D,h₁,h₂,h₃,hroof⟩ :=
    all_rays hf (isCompact_closedBall rest r) ho he hw (by linarith) (by linarith) hη
  let L := 2 * leftFast.τ + 1
  have hL : 0 < L := by unfold L; have := leftFast.τ_pos; positivity
  refine ⟨w,g,D,h₁,h₂,h₃,?_⟩
  filter_upwards [hroof,control hf hr ho hb he hw hL.le,self_mem_nhdsWithin]
    with ε hroof' hc hε
  obtain ⟨roof,graph,estimate⟩ := hroof'
  refine ⟨roof,graph,?_⟩
  intro T U h z hz htop
  have hcap := h.cap (div_pos hL (show 0 < ε from hε))
  have hk := hcap.background hb (fun p hp =>
    Metric.ball_subset_closedBall (hc T U h p ⟨hp.1,(lt_min_iff.mp hp.2).1⟩
      (lt_min_iff.mp hp.2).2.le))
  have ht' : z.1 < L/ε := (htop.trans (graph.1.bounds z.2).2).trans_lt
    (div_lt_div_of_pos_right (show 2 * leftFast.τ < L by unfold L; linarith) hε)
  exact estimate _ _ hk hcap.datum z ⟨hz.1,lt_min hz.2 ht'⟩ htop

/-- A numerical width and a fixed entry time suffice for the cubic
weak-wave estimate used by the spacing comparison. -/
theorem spacing (hη : 0 < η) :
    ∃ w γ : ℝ, 0 < w ∧ 0 < γ ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ roof : ℝ → ℝ, EarlierGraph ε η w roof ∧
        ∀ T U, Regular T U ε → ∀ z, Below T z → z.1 ≤ roof z.2 →
          ∀ i, γ * ε ≤ Interaction.spacing (X U i) (z.1,α U i z) := by
  obtain ⟨w,g,_,hw,hg,_,h⟩ := regular_truncations (A := 18) (τ := 73)
    (by norm_num) (by norm_num) hη
  refine ⟨w,g,hw,hg,?_⟩
  filter_upwards [h] with ε he
  obtain ⟨roof,graph,hh⟩ := he
  exact ⟨roof,graph,fun T U h z hz ht => (hh T U h z hz ht).spacing⟩

end MHDFourCusp.Regional
end
