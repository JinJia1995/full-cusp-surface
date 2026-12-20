import FullCuspCurveLimit

/-!
# Compactness and upper semicontinuity of causal pasts

We extend each path by keeping both endpoints fixed outside the time
interval of travel. A compact state set only bounds speeds locally in
the development. We therefore take limits first at the times where the
family stays near an interior point. These times form an open set.
If the limiting curve could cease to exist on its way back, completeness
would supply a new endpoint in the development. The speed estimate
there would give convergence at the very time of the alleged exit.
-/

namespace Cusp.FullBoundary
open Set Filter Cartesian FullAtlas
open scoped Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Problem n E} {d : Development P}

/-- A development is represented by a total function, but values assigned
outside its domain have no effect on the causal past of any of its points.
In particular the second function need not define a development. -/
theorem Development.past_eq_of_eqOn (d : Development P) {p : Space n}
    (hp : p ∈ d.dom) {v : Space n → E} (agree : EqOn v d.sol d.dom) :
    past P.B v p = past P.B d.sol p := by
  ext q
  constructor
  · rintro (h|⟨γ,a,ha,hab,hq,endpt,ta,cc,arc⟩)
    · exact Or.inl h
    have inside := cannot_exit d.relative d.complete ha arc cc ta (endpt.symm ▸ hp)
      (fun _ _ h => agree h)
    exact Or.inr ⟨γ,a,ha,hab,hq,endpt,ta,cc,arc.transfer le_rfl
      (fun _ h => agree (inside (Ioc_subset_Icc_self h)))⟩
  · rintro (h|⟨γ,a,ha,hab,hq,endpt,ta,cc,arc⟩)
    · exact Or.inl h
    have inside := cannot_exit d.relative d.complete ha arc cc ta (endpt.symm ▸ hp)
      (fun _ _ _ => rfl)
    exact Or.inr ⟨γ,a,ha,hab,hq,endpt,ta,cc,arc.transfer le_rfl
      (fun _ h => (agree (inside (Ioc_subset_Icc_self h))).symm)⟩

namespace PastLimit

structure Leg (d : Development P) where
  a : ℝ
  b : ℝ
  nonneg : 0 ≤ a
  ordered : a ≤ b
  γ : ℝ → Space n
  cont : ContinuousOn γ (Icc a b)
  clock : ∀ t ∈ Icc a b, time n (γ t) = t
  inside : MapsTo γ (Icc a b) d.dom
  law : a < b → Arc P.B d.sol γ a b

namespace Leg

variable (R : Leg d)

def cut (s : ℝ) := max R.a (min R.b s)
def curve (s : ℝ) := R.γ (R.cut s)

theorem cut_mem (s : ℝ) : R.cut s ∈ Icc R.a R.b :=
  ⟨le_max_left _ _,max_le R.ordered (min_le_left _ _)⟩

theorem continuous : Continuous R.curve :=
  R.cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) R.cut_mem

theorem live (s : ℝ) : R.curve s ∈ d.dom := R.inside (R.cut_mem s)

theorem eq {s : ℝ} (h : s ∈ Icc R.a R.b) : R.curve s = R.γ s := by
  rw [curve,cut,min_eq_right h.2,max_eq_right h.1]

theorem germ {s : ℝ} (h : s ∈ Ioo R.a R.b) : R.curve =ᶠ[𝓝 s] R.γ :=
  eventually_of_mem (isOpen_Ioo.mem_nhds h) fun _ ht => R.eq (Ioo_subset_Icc_self ht)

theorem piece {r s : ℝ} (hr : R.a < r) (hs : s < R.b) (hrs : r < s) :
    Arc P.B d.sol R.curve r s := by
  have old := R.law ((hr.trans hrs).trans hs)
  have sub : Icc r s ⊆ Ioo R.a R.b := Icc_subset_Ioo hr hs
  refine ⟨R.continuous.continuousOn,?_,?_,?_⟩
  · intro t ht
    have h := sub (Ioc_subset_Icc_self ht)
    rw [R.eq (Ioo_subset_Icc_self h)]
    exact R.clock _ (Ioo_subset_Icc_self h)
  · intro v w hv hvw hw
    have mid : Icc v w ⊆ Ioo R.a R.b := (Icc_subset_Icc hv.le hw).trans sub
    have der : EqOn (deriv R.curve) (deriv R.γ) (uIcc v w) := by
      rw [uIcc_of_le hvw]
      exact fun _ ht => (R.germ (mid ht)).deriv_eq
    obtain ⟨int,eq⟩ := old.ac v w (hr.trans hv) hvw (hw.trans hs.le)
    rw [R.eq (Ioo_subset_Icc_self (mid (right_mem_Icc.mpr hvw))),
      R.eq (Ioo_subset_Icc_self (mid (left_mem_Icc.mpr hvw))),intervalIntegral.integral_congr der]
    refine ⟨int.congr ?_,eq⟩
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
    exact (der (uIoc_subset_uIcc ht)).symm
  · filter_upwards [old.speed] with t ht hu
    have h := sub (Ioo_subset_Icc_self hu)
    rw [(R.germ h).deriv_eq,R.eq (Ioo_subset_Icc_self h)]
    exact ht h

/-- A bound for the velocities along the closed segment suffices,
even if the segment contains a time at which the path is clamped. -/
theorem travel {s t M : ℝ} (hs : s ≤ t) (hm : 0 < M)
    (bound : ∀ r ∈ Icc s t, ∀ v ∈ P.B (d.sol (R.curve r)), ‖v‖ ≤ M) :
    dist (R.curve t) (R.curve s) ≤ M * (t-s) := by
  have mono : R.cut s ≤ R.cut t := max_le_max le_rfl (min_le_min le_rfl hs)
  rcases mono.eq_or_lt with he|he
  · rw [curve,curve,he,dist_self]
    exact mul_nonneg hm.le (sub_nonneg.mpr hs)
  have left : s ≤ R.cut s := by
    have lt := he.trans_le (R.cut_mem t).2
    unfold cut at *
    rcases le_total s R.b with h|h
    · rw [min_eq_right h]
      exact le_max_right _ _
    rw [min_eq_left h,max_eq_right R.ordered] at lt
    exact False.elim (lt_irrefl _ lt)
  have right : R.cut t ≤ t := by
    have lt := (R.cut_mem s).1.trans_lt he
    apply max_le _ (min_le_right _ _)
    by_contra! bad
    rw [cut,max_eq_left ((min_le_right _ _).trans bad.le)] at lt
    exact lt_irrefl _ lt
  have a := R.law (((R.cut_mem s).1.trans_lt he).trans_le (R.cut_mem t).2)
  have restricted : Arc P.B d.sol R.γ (R.cut s) (R.cut t) := by
    have inc : Ioc (R.cut s) (R.cut t) ⊆ Ioc R.a R.b :=
      Ioc_subset_Ioc (R.cut_mem s).1 (R.cut_mem t).2
    refine ⟨a.cont.mono inc,fun r hr => a.time_eq r (inc hr),?_,?_⟩
    · exact fun x y hx hxy hy => a.ac x y ((R.cut_mem s).1.trans_lt hx) hxy
        (hy.trans (R.cut_mem t).2)
    · filter_upwards [a.speed] with r hr h
      exact hr (Ioo_subset_Ioo (R.cut_mem s).1 (R.cut_mem t).2 h)
  obtain ⟨q,hq,_,dist⟩ := bounded_arc_limit restricted he hm (by
    intro r hr
    have hmem := Icc_subset_Icc (R.cut_mem s).1 (R.cut_mem t).2 (Ioc_subset_Icc_self hr)
    rw [← R.eq hmem]
    exact bound _ (Icc_subset_Icc left right (Ioc_subset_Icc_self hr)))
  have original : Tendsto R.γ (𝓝[>] (R.cut s)) (𝓝 (R.γ (R.cut s))) :=
    (R.cont _ (R.cut_mem s)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioc_mem_nhdsGT he)
          ((Ioc_subset_Icc_self).trans (Icc_subset_Icc (R.cut_mem s).1 (R.cut_mem t).2)))))
  rw [tendsto_nhds_unique hq original] at dist
  exact dist.trans (mul_le_mul_of_nonneg_left (sub_le_sub right left) hm.le)

theorem travel_any {s t M : ℝ} (hm : 0 < M)
    (bound : ∀ r ∈ uIcc s t, ∀ v ∈ P.B (d.sol (R.curve r)), ‖v‖ ≤ M) :
    dist (R.curve s) (R.curve t) ≤ M * dist s t := by
  rcases le_total s t with h|h
  · rw [dist_comm,dist_comm s,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    rw [uIcc_of_le h] at bound
    exact R.travel h hm bound
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    rw [uIcc_of_ge h] at bound
    exact R.travel h hm bound

end Leg

theorem represent {p q : Space n} (hp : p ∈ d.dom) (hq : q ∈ past P.B d.sol p) :
    ∃ R : Leg d, R.curve R.b = p ∧ R.curve R.a = q := by
  rcases hq with rfl|⟨γ,a,ha,hab,hq,hp',ta,cc,arc⟩
  · let R : Leg d := ⟨time n q,time n q,d.nonneg hp,le_rfl,fun _ => q,continuousOn_const,
      fun _ h => (le_antisymm h.2 h.1).symm,fun _ _ => hp,fun h => (lt_irrefl _ h).elim⟩
    exact ⟨R,rfl,rfl⟩
  have inside := cannot_exit d.relative d.complete ha arc cc ta (hp'.symm ▸ hp)
    (fun _ _ _ => rfl)
  have clock (r) (hr : r ∈ Icc a (time n p)) : time n (γ r) = r := by
    rcases hr.1.eq_or_lt with h|h
    · exact h ▸ ta
    exact arc.time_eq _ ⟨h,hr.2⟩
  let R : Leg d := ⟨a,time n p,ha,hab.le,γ,cc,clock,inside,fun _ => arc⟩
  exact ⟨R,(R.eq (right_mem_Icc.mpr hab.le)).trans hp',
    (R.eq (left_mem_Icc.mpr hab.le)).trans hq⟩

theorem neighborhood (vel : RegularVelocity P) {z : Space n} (hz : z ∈ d.dom)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r > (0 : ℝ), r < ε ∧ Metric.closedBall z r ∩ world n ⊆ d.dom ∧
      ∃ M > (0 : ℝ), ∀ q ∈ Metric.closedBall z r ∩ world n,
        ∀ w ∈ P.B (d.sol q), ‖w‖ ≤ M := by
  obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp (d.relative.mem_nhds (Or.inr hz))
  let r := min (ρ/2) (ε/2)
  have hr : 0 < r := lt_min (half_pos hρ) (half_pos he)
  let K := Metric.closedBall z r ∩ world n
  have small : K ⊆ d.dom := fun _ h => omit_neg h.2
    (sub (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hρ)) h.1))
  have cp : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (time n).continuous)
  obtain ⟨M,hm,hM,_⟩ := vel.regular (d.sol '' K)
    (cp.image_of_continuousOn (d.cont.mono small)) (image_subset_iff.mpr (fun _ h => d.safe (small h)))
  exact ⟨r,hr,(min_le_right _ _).trans_lt (half_lt_self he),small,M,one_pos.trans_le hm,
    fun _ h => hM _ (mem_image_of_mem _ h)⟩

theorem strict_dist {s t v : ℝ} (hv : v ∈ uIcc s t) (hne : v ≠ t) :
    dist s v < dist s t := by
  rcases mem_uIcc.mp hv with h|h
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h.1),
      abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    linarith only [lt_of_le_of_ne h.2 hne]
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.2),
      abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    linarith only [lt_of_le_of_ne h.1 hne.symm]

/-- Reach the first sphere before leaving it in either direction of travel. -/
theorem first_sphere {f : ℝ → ℝ} (cont : Continuous f) {s t r : ℝ}
    (h : f s < r) (exit : r ≤ f t) :
    ∃ u ∈ uIcc s t, f u = r ∧ ∀ v ∈ uIcc s u, f v ≤ r := by
  let S := uIcc s t ∩ f ⁻¹' {r}
  have cp : IsCompact S := isCompact_uIcc.inter_right (isClosed_singleton.preimage cont)
  obtain ⟨w,hw,he⟩ := intermediate_value_uIcc cont.continuousOn (mem_uIcc_of_le h.le exit)
  obtain ⟨u,hu,low⟩ := cp.exists_isMinOn ⟨w,hw,he⟩ ((continuous_const (y := s)).dist continuous_id).continuousOn
  refine ⟨u,hu.1,hu.2,?_⟩
  intro v hv
  by_contra! bad
  obtain ⟨y,hy,eq⟩ := intermediate_value_uIcc cont.continuousOn (mem_uIcc_of_le h.le bad.le)
  have bound := low (show y ∈ S from ⟨uIcc_subset_uIcc_left hu.1 (uIcc_subset_uIcc_left hv hy),eq⟩)
  have diff : v ≠ u := fun e => bad.ne ((show f u = r from hu.2).symm.trans (congrArg f e.symm))
  exact (not_lt_of_ge bound) ((Real.dist_left_le_of_mem_uIcc hy).trans_lt (strict_dist hv diff))

/-- Speeds in one compact neighborhood give a time of confinement
uniform over all paths entering the smaller ball. -/
theorem confinement (vel : RegularVelocity P) {z : Space n} (hz : z ∈ d.dom)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ K : Set (Space n), IsCompact K ∧ K ⊆ d.dom ∧
      ∀ R : Leg d, ∀ s t : ℝ, dist (R.curve s) z < r → dist s t < δ →
        R.curve t ∈ K ∧ dist (R.curve t) z < ε := by
  obtain ⟨ρ,hρ,small,inside,M,hM,speed⟩ := neighborhood vel hz he
  refine ⟨ρ/2,half_pos hρ,ρ/2/M,by positivity,Metric.closedBall z ρ ∩ world n,
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (time n).continuous),
    inside,?_⟩
  intro R s t near short
  suffices h : dist (R.curve t) z < ρ from
    ⟨⟨Metric.mem_closedBall.mpr h.le,d.nonneg (R.live t)⟩,h.trans small⟩
  by_contra! exit
  obtain ⟨u,hu,eq,stays⟩ := first_sphere (R.continuous.dist (continuous_const (y := z)))
    (near.trans (half_lt_self hρ)) exit
  have val := R.travel_any (s := s) (t := u) hM (fun v hv =>
    speed _ ⟨Metric.mem_closedBall.mpr (stays v hv),d.nonneg (R.live v)⟩)
  have width := (lt_div_iff₀' hM).mp ((Real.dist_left_le_of_mem_uIcc hu).trans_lt short)
  have tri := dist_triangle (R.curve u) (R.curve s) z
  rw [dist_comm (R.curve u) (R.curve s)] at tri
  change dist (R.curve u) z = ρ at eq
  linarith only [tri,eq,val,width,near]

variable {ι : Type} (L : Ultrafilter ι) (R : ι → Leg d)
local notation "𝕌" => (L : Filter ι)

def limit (t : ℝ) := limUnder 𝕌 (fun i => (R i).curve t)

def good : Set ℝ :=
  {t | limit L R t ∈ d.dom ∧ Tendsto (fun i => (R i).curve t) 𝕌 (𝓝 (limit L R t))}

theorem in_good {t : ℝ} {z : Space n} (hz : z ∈ d.dom)
    (h : Tendsto (fun i => (R i).curve t) 𝕌 (𝓝 z)) : t ∈ good L R := by
  have eq : limit L R t = z := h.limUnder_eq
  simp only [good,mem_setOf_eq,eq]
  exact ⟨hz,h⟩

theorem moving (vel : RegularVelocity P) {t : ℝ} {z : Space n}
    (hz : z ∈ d.dom) {r s : ι → ℝ} (hr : Tendsto r 𝕌 (𝓝 t)) (hs : Tendsto s 𝕌 (𝓝 t))
    (h : Tendsto (fun i => (R i).curve (r i)) 𝕌 (𝓝 z)) :
    Tendsto (fun i => (R i).curve (s i)) 𝕌 (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ,hρ,δ,hδ,_,_,_,stay⟩ := confinement vel hz hε
  have close := hr.dist hs
  rw [dist_self] at close
  filter_upwards [h.eventually (Metric.ball_mem_nhds z hρ),
    close.eventually (gt_mem_nhds hδ)] with i hi he
  exact (stay (R i) _ _ (Metric.mem_ball.mp hi) he).2

theorem good_open (vel : RegularVelocity P) : IsOpen (good L R) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨r,hr,δ,hδ,K,cp,inside,stay⟩ := confinement vel ht.1 one_pos
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  have within : ∀ᶠ i in 𝕌, (R i).curve s ∈ K := by
    filter_upwards [ht.2.eventually (Metric.ball_mem_nhds _ hr)] with i hi
    exact (stay (R i) t s (Metric.mem_ball.mp hi) (by rwa [dist_comm,← Metric.mem_ball])).1
  obtain ⟨q,hq,lim⟩ := cp.ultrafilter_le_nhds' (L.map (fun i => (R i).curve s)) within
  exact in_good L R (inside hq) lim

theorem regular (vel : RegularVelocity P) :
    TendstoLocallyUniformlyOn (fun i => (R i).curve) (limit L R) 𝕌 (good L R) := by
  intro u hu t ht
  obtain ⟨ε,hε,small⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨r,hr,δ,hδ,_,_,_,stay⟩ := confinement vel ht.1 (half_pos hε)
  have near : ∀ᶠ i in 𝕌, ∀ s ∈ Metric.ball t δ,
      dist ((R i).curve s) (limit L R t) < ε/2 := by
    filter_upwards [ht.2.eventually (Metric.ball_mem_nhds _ hr)] with i hi
    intro s hs
    exact (stay (R i) t s (Metric.mem_ball.mp hi) (by rwa [dist_comm,← Metric.mem_ball])).2
  refine ⟨Metric.ball t δ ∩ good L R,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)) self_mem_nhdsWithin,?_⟩
  filter_upwards [near] with i hi
  rintro s ⟨hs,live⟩
  have bound : dist (limit L R s) (limit L R t) ≤ ε/2 :=
    le_of_tendsto (live.2.dist tendsto_const_nhds) (near.mono fun _ h => (h s hs).le)
  apply small
  refine (dist_triangle _ (limit L R t) _).trans_lt ?_
  rw [dist_comm (limit L R t)]
  linarith only [bound,hi s hs]

theorem continuous_limit (vel : RegularVelocity P) : ContinuousOn (limit L R) (good L R) :=
  (regular L R vel).continuousOn (Eventually.of_forall fun i => (R i).continuous.continuousOn)

/-- An endpoint furnished by completeness is the actual ultralimit
of the clamped curves evaluated at the missing time. -/
theorem recover (vel : RegularVelocity P) {r b : ℝ} (hr : r < b)
    (inside : Ioc r b ⊆ good L R) {q : Space n} (hq : q ∈ d.dom)
    (lim : Tendsto (limit L R) (𝓝[>] r) (𝓝 q)) : r ∈ good L R := by
  apply in_good L R hq
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ,hρ,δ,hδ,_,_,_,stay⟩ := confinement vel hq hε
  obtain ⟨s,hs,near,hz⟩ := ((show ∀ᶠ s in 𝓝[>] r, s ∈ Ioc r b from Ioc_mem_nhdsGT hr).and
    ((show ∀ᶠ s in 𝓝[>] r, s ∈ Metric.ball r δ from
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)).and
      (lim.eventually (Metric.ball_mem_nhds _ hρ)))).exists
  filter_upwards [(inside hs).2.eventually (Metric.isOpen_ball.mem_nhds hz)] with i hi
  exact (stay (R i) s r (Metric.mem_ball.mp hi) (Metric.mem_ball.mp near)).2

variable {a b : ℝ}

theorem arc (vel : RegularVelocity P)
    (ha : Tendsto (fun i => (R i).a) 𝕌 (𝓝 a)) (hb : Tendsto (fun i => (R i).b) 𝕌 (𝓝 b))
    {v : ℝ} (low : a ≤ v) (lt : v < b) (all : Ioc v b ⊆ good L R) :
    Arc P.B d.sol (limit L R) v b := by
  apply arc_limit (Λ := 𝕌) (γi := fun i => (R i).curve) vel d lt
    ((continuous_limit L R vel).mono all) (fun _ h => (all h).1)
  intro r s hr hrs hs
  have subset : Icc r s ⊆ good L R := fun _ h => all ⟨hr.trans_le h.1,h.2.trans hs.le⟩
  refine ⟨(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    ((regular L R vel).mono subset),?_⟩
  filter_upwards [ha.eventually (gt_mem_nhds (low.trans_lt hr)),
    hb.eventually (lt_mem_nhds hs)] with i hi hj
  exact ⟨(R i).piece hi hj hrs,fun r _ => (R i).live r⟩

theorem whole (vel : RegularVelocity P)
    (ha : Tendsto (fun i => (R i).a) 𝕌 (𝓝 a)) (hb : Tendsto (fun i => (R i).b) 𝕌 (𝓝 b))
    (top : b ∈ good L R) : Icc a b ⊆ good L R := by
  intro t ht
  by_contra bad
  let S := Icc a b ∩ (good L R)ᶜ
  have cp : IsCompact S := isCompact_Icc.inter_right (good_open L R vel).isClosed_compl
  obtain ⟨r,hr,upper⟩ := cp.exists_isMaxOn ⟨t,ht,bad⟩ continuous_id.continuousOn
  have lt : r < b := lt_of_le_of_ne hr.1.2 (fun e => hr.2 (e.symm ▸ top))
  have inside : Ioc r b ⊆ good L R := by
    intro s hs
    by_contra out
    exact (not_le_of_gt hs.1)
      (upper (show s ∈ S from ⟨⟨hr.1.1.trans hs.1.le,hs.2⟩,out⟩))
  have law := arc L R vel ha hb hr.1.1 lt inside
  have nonneg : 0 ≤ a := ge_of_tendsto ha (Eventually.of_forall fun i => (R i).nonneg)
  obtain ⟨p,hp,lim⟩ := d.complete (nonneg.trans hr.1.1) lt law (fun _ h => (inside h).1)
  exact hr.2 (recover L R vel lt inside hp lim)

/-- A convergent family of upper endpoints has a convergent family
of lower endpoints along the same ultrafilter. -/
theorem endpoints (vel : RegularVelocity P)
    {p : Space n} (hp : p ∈ d.dom)
    (endpt : Tendsto (fun i => (R i).curve (R i).b) 𝕌 (𝓝 p)) :
    ∃ q ∈ past P.B d.sol p, Tendsto (fun i => (R i).curve (R i).a) 𝕌 (𝓝 q) := by
  have finish (i) : time n ((R i).curve (R i).b) = (R i).b := by
    have h := right_mem_Icc.mpr (R i).ordered
    rw [(R i).eq h]
    exact (R i).clock _ h
  have hb : Tendsto (fun i => (R i).b) 𝕌 (𝓝 (time n p)) :=
    (((time n).continuous.tendsto p).comp endpt).congr' (Eventually.of_forall finish)
  have small : ∀ᶠ i in 𝕌, (R i).a ∈ Icc 0 (time n p+1) := by
    filter_upwards [hb.eventually (gt_mem_nhds (lt_add_one _))] with i hi
    exact ⟨(R i).nonneg,(R i).ordered.trans hi.le⟩
  obtain ⟨a,ha₀,ha'⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (L.map (fun i => (R i).a)) small
  have ha : Tendsto (fun i => (R i).a) 𝕌 (𝓝 a) := ha'
  have ab : a ≤ time n p :=
    le_of_tendsto_of_tendsto ha hb (Eventually.of_forall fun i => (R i).ordered)
  have top := moving L R vel hp hb tendsto_const_nhds endpt
  have high : limit L R (time n p) = p := top.limUnder_eq
  have all := whole L R vel ha hb (in_good L R hp top)
  have low := all (left_mem_Icc.mpr ab)
  have bot := moving L R vel low.1 tendsto_const_nhds ha low.2
  refine ⟨limit L R a,?_,bot⟩
  rcases ab.eq_or_lt with he|he
  · exact Or.inl (he ▸ high)
  have start : time n (limit L R a) = a := by
    refine tendsto_nhds_unique_of_eventuallyEq (((time n).continuous.tendsto _).comp bot) ha ?_
    refine Eventually.of_forall fun i => ?_
    have h := left_mem_Icc.mpr (R i).ordered
    rw [Function.comp_apply,(R i).eq h]
    exact (R i).clock _ h
  exact Or.inr ⟨limit L R,a,ha₀.1,he,rfl,high,start,
    (continuous_limit L R vel).mono all,arc L R vel ha hb le_rfl he
      (Ioc_subset_Icc_self.trans all)⟩

theorem lift (vel : RegularVelocity P)
    {p : Space n} (hp : p ∈ d.dom) {x y : ι → Space n} (tend : Tendsto x 𝕌 (𝓝 p))
    (members : ∀ᶠ i in 𝕌, x i ∈ d.dom ∧ y i ∈ past P.B d.sol (x i)) :
    ∃ q ∈ past P.B d.sol p, Tendsto y 𝕌 (𝓝 q) := by
  have pick (i : ι) : ∃ R : Leg d, x i ∈ d.dom ∧ y i ∈ past P.B d.sol (x i) →
      R.curve R.b = x i ∧ R.curve R.a = y i := by
    by_cases hi : x i ∈ d.dom ∧ y i ∈ past P.B d.sol (x i)
    · obtain ⟨R,h⟩ := represent hi.1 hi.2
      exact ⟨R,fun _ => h⟩
    obtain ⟨R,_⟩ := represent hp (self_past _ _ _)
    exact ⟨R,fun h => (hi h).elim⟩
  choose S hS using pick
  have limit : Tendsto (fun i => (S i).curve (S i).b) 𝕌 (𝓝 p) :=
    tend.congr' (members.mono fun i hi => (hS i hi).1.symm)
  obtain ⟨q,hq,lim⟩ := endpoints L S vel hp limit
  exact ⟨q,hq,lim.congr' (members.mono fun i hi => (hS i hi).2)⟩

end PastLimit

theorem past_compact (vel : RegularVelocity P) (d : Development P)
    (p : Space n) (hp : p ∈ d.dom) :
    IsCompact (past P.B d.sol p) := by
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun L h => ?_
  exact PastLimit.lift L vel hp (x := fun _ => p) (y := id)
    tendsto_const_nhds (eventually_of_mem h fun _ hq => ⟨hp,hq⟩)

theorem past_upper (vel : RegularVelocity P) (d : Development P)
    (p : Space n) (hp : p ∈ d.dom)
    (O : Set (Space n)) (op : IsOpen O) (all : past P.B d.sol p ⊆ O) :
    ∀ᶠ p' in 𝓝[world n] p, past P.B d.sol p' ⊆ O := by
  by_contra fail
  let bad := {z | ¬ past P.B d.sol z ⊆ O}
  have freq : ∃ᶠ z in 𝓝[world n] p, z ∈ bad := by simpa only [Filter.Frequently,bad,mem_setOf_eq,not_not] using fail
  let F := 𝓝[world n] p ⊓ 𝓟 bad
  haveI : NeBot F := frequently_iff_neBot.mp freq
  let L := Ultrafilter.of F
  have near : (L : Filter (Space n)) ≤ 𝓝[world n] p :=
    (Ultrafilter.of_le F).trans inf_le_left
  have outside : bad ∈ (L : Filter (Space n)) :=
    le_principal_iff.mp ((Ultrafilter.of_le F).trans inf_le_right)
  have pick (z : Space n) : ∃ y, z ∈ bad → y ∈ past P.B d.sol z ∧ y ∉ O := by
    by_cases h : z ∈ bad
    · obtain ⟨y,hy⟩ := not_subset.mp h
      exact ⟨y,fun _ => hy⟩
    exact ⟨p,fun he => (h he).elim⟩
  choose y hy using pick
  obtain ⟨q,hq,lim⟩ := PastLimit.lift L vel hp (x := id) (y := y)
    (near.trans nhdsWithin_le_nhds) (by
      filter_upwards [near (d.near hp),outside] with z hz h
      exact ⟨hz,(hy z h).1⟩)
  obtain ⟨z,hz,inside⟩ := ((show ∀ᶠ z in (L : Filter (Space n)), z ∈ bad from outside).and
    (lim.eventually (op.mem_nhds (all hq)))).exists
  exact (hy z hz).2 inside

end
end Cusp.FullBoundary

#print axioms Cusp.FullBoundary.past_compact
#print axioms Cusp.FullBoundary.past_upper
#print axioms Cusp.FullBoundary.Development.past_eq_of_eqOn
