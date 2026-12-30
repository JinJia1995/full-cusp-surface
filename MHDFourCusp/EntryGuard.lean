import MHDFourCusp.EntryTheorem

/-!
# Removing the a priori restriction on the state

For any regular graph we draw the earlier graph cut off by the forward
cones of points where the state has left a given ball. Its slope is still
at most 1/2. Compactness of a slightly larger backward cone shows that
every point whose entire past stays strictly inside the ball lies strictly
below the earlier graph. The estimates on that graph exclude a first exit
by continuity.
-/

set_option autoImplicit false
namespace MHDFourCusp.Entry
open Filter Set Topology Wall MHD
open PlaneFlow (Below Slope cone compact_cone)
open PlaneRays (Background Entrance)
open scoped ContDiff
noncomputable section

structure RegularData (T : ℝ → ℝ) (U : Wall.Field State) (b ε : ℝ) : Prop where
  slope : Slope T
  data : Datum T U ε
  physical : ∀ p, Below T p → PlaneEquations.SolutionAt b U p
  smooth : ∀ p, Below T p → ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ U z

def bad (U : Wall.Field State) (r : ℝ) :=
  {z : Point | 0 ≤ z.1} ∩ (interior {z | U z ∈ Metric.ball rest r})ᶜ

def arrival (x : ℝ) (z : Point) := z.1 + 1/2 * |z.2 - x|

def levels (T : ℝ → ℝ) (U : Wall.Field State) (r x : ℝ) :=
  insert (T x) (arrival x '' bad U r)

def reduced (T : ℝ → ℝ) (U : Wall.Field State) (r x : ℝ) := sInf (levels T U r x)

variable {T : ℝ → ℝ} {U : Wall.Field State} {r b ε : ℝ} {p : Point}

theorem arrival_le {z : Point} (hz : 0 ≤ z.1) : arrival p.2 z ≤ p.1 ↔ z ∈ cone p := by
  unfold arrival
  constructor
  · intro h
    exact ⟨⟨hz,by linarith [abs_nonneg (z.2-p.2)]⟩,by linarith⟩
  · intro h
    linarith [h.2]

theorem levels_bdd (T : ℝ → ℝ) (U : Wall.Field State) (r x : ℝ) :
    BddBelow (levels T U r x) := by
  refine ⟨min (T x) 0,?_⟩
  intro y hy
  rcases mem_insert_iff.mp hy with e|⟨z,hz,rfl⟩
  · exact (min_le_left ..).trans_eq e.symm
  · exact (min_le_right ..).trans (add_nonneg hz.1 (by positivity))

theorem reduced_le (T : ℝ → ℝ) (U : Wall.Field State) (r x : ℝ) :
    reduced T U r x ≤ T x := csInf_le (levels_bdd ..) (mem_insert _ _)

theorem reduced_arrival {z : Point} (hz : z ∈ bad U r) (x : ℝ) :
    reduced T U r x ≤ arrival x z :=
  csInf_le (levels_bdd ..) (mem_insert_of_mem _ ⟨z,hz,rfl⟩)

theorem reduced_slope (h : Slope T) : Slope (reduced T U r) := by
  intro x y
  rw [sub_le_comm]
  apply le_csInf ⟨T y,mem_insert _ _⟩
  intro v hv
  rcases mem_insert_iff.mp hv with e|⟨z,hz,rfl⟩
  · linarith [h x y,reduced_le T U r x]
  · have l := reduced_arrival (T := T) hz x
    have a := abs_sub_le z.2 y x
    rw [abs_sub_comm y x] at a
    unfold arrival at l ⊢
    linarith

theorem reduced_inside (hp : Below (reduced T U r) p) :
    Below T p ∧ U p ∈ Metric.ball rest r := by
  refine ⟨⟨hp.1,hp.2.trans_le (reduced_le ..)⟩,?_⟩
  by_contra h
  have hb : p ∈ bad U r := ⟨hp.1,fun e => h (interior_subset (s := {z | U z ∈ Metric.ball rest r}) e)⟩
  have he := reduced_arrival (T := T) hb p.2
  simp [arrival] at he
  exact not_le_of_gt hp.2 he

theorem reduced_below (d : RegularData T U b ε) (hp : Below T p)
    (good : ∀ z ∈ cone p, U z ∈ Metric.ball rest r) :
    Below (reduced T U r) p := by
  have ht (z) (hz : z ∈ bad U r) : p.1 < arrival p.2 z := by
    apply lt_of_not_ge
    intro h
    have hcone := (arrival_le hz.1).mp h
    have hreg := d.physical _ (hp.cone_subset d.slope hcone)
    exact hz.2 (mem_interior_iff_mem_nhds.mpr
      (hreg.diff.continuousAt (Metric.isOpen_ball.mem_nhds (good z hcone))))
  let q := (p.1+1,p.2)
  let D := cone q ∩ bad U r
  have hc : IsCompact D := (compact_cone q).inter_right
    ((isClosed_le continuous_const continuous_fst).inter isOpen_interior.isClosed_compl)
  have gap : ∃ a, p.1 < a ∧ ∀ z ∈ bad U r, a ≤ arrival p.2 z := by
    have outside (z) (hz : z ∈ bad U r) (no : z ∉ D) : p.1+1 ≤ arrival p.2 z :=
      le_of_not_ge fun h => no ⟨(arrival_le (p := q) hz.1).mp h,hz⟩
    by_cases h : D.Nonempty
    · obtain ⟨w,hw,hm⟩ := hc.exists_isMinOn h
        (f := arrival p.2) (by unfold arrival; fun_prop)
      refine ⟨min (p.1+1) (arrival p.2 w),lt_min (by linarith) (ht w hw.2),fun z hz => ?_⟩
      by_cases h' : z ∈ D
      · exact (min_le_right ..).trans (hm h')
      · exact (min_le_left ..).trans (outside z hz h')
    · exact ⟨p.1+1,by linarith,fun z hz => outside z hz (fun h' => h ⟨z,h'⟩)⟩
  obtain ⟨a,ha,hcost⟩ := gap
  refine ⟨hp.1,(lt_min hp.2 ha).trans_le (le_csInf ⟨T p.2,mem_insert _ _⟩ ?_)⟩
  intro v hv
  rcases mem_insert_iff.mp hv with e|⟨z,hz,rfl⟩
  · exact (min_le_left ..).trans_eq e.symm
  · exact (min_le_right ..).trans (hcost z hz)

theorem initial_ball {M : ℝ} {N : ℕ} (d : RegularData T U b ε)
    (hi : Initial N M) (he : 0 < ε) (hr : M*ε < r) (a : ℝ) :
    U (0,a) ∈ Metric.ball rest r := by
  rw [Metric.mem_ball,dist_eq_norm,d.data.initial,MHD.data,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos he,mul_comm]
  exact (mul_le_mul_of_nonneg_right (hi.state a) he.le).trans_lt hr

theorem reduce_data (d : RegularData T U b ε)
    (h₀ : ∀ x, U (0,x) ∈ Metric.ball rest r)
    (bound : ∀ i, ∀ u ∈ Metric.closedBall rest r, |eigenvalue i u| < 2) :
    Background (reduced T U r) U b (Metric.closedBall rest r) ∧
      Datum (reduced T U r) U ε := by
  have init (x : ℝ) : Below (reduced T U r) (0,x) := by
    apply reduced_below d (d.data.below x)
    intro z hz
    obtain ⟨⟨l,u⟩,a⟩ := hz
    change z.1 ≤ 0 at u
    change |z.2-x| ≤ 2*(0-z.1) at a
    have t := le_antisymm u l
    have e : z.2 = x := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa [t] using a))
    rw [show z = (0,x) from Prod.ext t e]
    exact h₀ x
  have hk (z) (hz : Below (reduced T U r) z) :=
    Metric.ball_subset_closedBall (reduced_inside hz).2
  exact ⟨⟨reduced_slope d.slope,fun _ hz => d.physical _ (reduced_inside hz).1,
    fun _ hz => d.smooth _ (reduced_inside hz).1,hk,fun i z hz => bound i _ (hk z hz)⟩,
    fun x => (init x).2,d.data.initial⟩

/-- When all earlier times lie in a smaller ball, continuity places the
terminal state in its closure. No estimate on a terminal derivative occurs. -/
theorem tip_ball (d : RegularData T U b ε) (hp : Below T p) (hr : 0 < r)
    (hi : ∀ x, U (0,x) ∈ Metric.ball rest r)
    (past : ∀ z ∈ cone p, z.1 < p.1 → U z ∈ Metric.ball rest (r/2)) :
    U p ∈ Metric.ball rest r := by
  rcases hp.1.eq_or_lt with e|l
  · rw [show p = (0,p.2) from Prod.ext e.symm rfl]
    exact hi _
  have vert (s) (hs : s ∈ Icc 0 p.1) : (s,p.2) ∈ cone p := by
    refine ⟨hs,?_⟩
    simp only [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2)
  let f := fun s => U (s,p.2)
  have cont : ContinuousOn f (closure (Ico 0 p.1)) := by
    rw [closure_Ico l.ne]
    intro s hs
    exact ((d.physical _ (hp.cone_subset d.slope (vert s hs))).diff.continuousAt.comp (f := fun u => (u,p.2))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have toBall : MapsTo f (Ico 0 p.1) (Metric.closedBall rest (r/2)) :=
    fun s hs => Metric.ball_subset_closedBall
      (past _ (vert s (Ico_subset_Icc_self hs)) hs.2)
  have endpt := toBall.closure_of_continuousOn cont
  rw [closure_Ico l.ne,Metric.isClosed_closedBall.closure_eq] at endpt
  exact Metric.closedBall_subset_ball (half_lt_self hr) (endpt (right_mem_Icc.mpr hp.1))

theorem no_exit (d : RegularData T U b ε) (hp : Below T p) (hr : 0 < r)
    (hi : ∀ x, U (0,x) ∈ Metric.ball rest r)
    (bound : ∀ z ∈ cone p, Below (reduced T U r) z → U z ∈ Metric.ball rest (r/2)) :
    Below (reduced T U r) p := by
  have known (q) (hq : q ∈ cone p) : U q ∈ Metric.ball rest (r/2) := by
    have hq' : Below T q := hp.cone_subset d.slope hq
    apply Bootstrap.cone_induction le_rfl hq'.1 (fun z => U z ∈ Metric.ball rest (r/2))
    · intro z hz good
      exact (d.physical _ (hq'.cone_subset d.slope hz.1)).diff.continuousAt.eventually
        (Metric.isOpen_ball.eventually_mem good)
    intro z hz past
    have sub := PlaneFlow.cone_mono hq hz.1
    have hz' : Below T z := hp.cone_subset d.slope sub
    have earlier : ∀ y ∈ cone z, y.1 < z.1 → U y ∈ Metric.ball rest (r/2) :=
      fun y hy => past y ⟨hy,hy.1.1⟩
    apply bound z sub
    apply reduced_below d hz'
    intro y hy
    rcases hy.1.2.eq_or_lt with e|l
    · have he : y.2 = z.2 :=
        sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa [e] using hy.2))
      rw [show y = z from Prod.ext e he]
      exact tip_ball d hz' hr hi earlier
    · exact Metric.ball_subset_ball (half_lt_self hr).le (earlier y hy l)
  exact reduced_below d hp (fun q hq => Metric.ball_subset_ball (half_lt_self hr).le (known q hq))

end
end MHDFourCusp.Entry

