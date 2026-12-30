import MHDFourCusp.PlaneBoundary

/-!
# The four smooth roofs and the extent of every principal strip

Each of the four roofs raises a different plateau of the earlier graph.
Their positive increments have disjoint supports in the sense that at
each position at most one increment is positive. This makes their maximum
smooth as well.

To locate a point whose inverse label lies in the principal interval, we
follow its characteristic backwards. If the point survived until the
endpoint time or beyond, its characteristic would meet that time inside
the flat part of the corresponding roof. This contradicts the strict
inequality defining the regular region. The argument uses only a backward
trajectory inside the solution domain.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology Family MHD MHD.Linearized
open PlaneFlow (Point Below Slope)
open PlaneRays (α X)
open scoped ContDiff

variable {ε η w D r : ℝ} {C t a x θ : Family → ℝ} {T R : ℝ → ℝ}
  {S : Family → ℝ → ℝ} {U : PlaneRays.Profile} {i j : Family} {z : Point} {y : ℝ}

/-- The geometry used in the estimates does not involve the solution. -/
structure Plateaus (ε η w : ℝ) (R T : ℝ → ℝ) (θ t : Family → ℝ)
    (S : Family → ℝ → ℝ) : Prop where
  joint : T = unionTop S
  stages : ∀ i, θ i ∈ Ioo (0:ℝ) 1 ∧ t i = finalTime i ε η (θ i) ∧
    RaisedStage ε η w i R (θ i) (S i)

namespace Plateaus

variable (g : Plateaus ε η w R T θ t S)
include g

theorem stage (i : Family) : RaisedStage ε η w i R (θ i) (S i) := (g.stages i).2.2

theorem le (i : Family) (y : ℝ) : S i y ≤ T y :=
  (le_unionTop S i y).trans_eq (congrFun g.joint y).symm

theorem cover (y : ℝ) : ∃ i, S i y = T y := by
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.univ : Finset Family).Nonempty from ⟨leftFast,Finset.mem_univ _⟩)
    (fun j => S j y)
  exact ⟨i,he.symm.trans (congrFun g.joint y).symm⟩

theorem top (y : ℝ) : T y ≤ 2*leftFast.τ/ε := by
  obtain ⟨i,hi⟩ := g.cover y
  exact hi.symm.trans_le ((g.stage i).top y)

/-- Taking the maximum cannot introduce a corner. -/
theorem as_sum : T = fun y => R y + ∑ i, (S i y - R y) := by
  funext y
  obtain ⟨i,hi⟩ := g.cover y
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),add_sub_cancel,hi]
  intro j _ hji
  apply sub_eq_zero.mpr
  rcases ((g.stage j).lower y).eq_or_lt with he | hj
  · exact he.symm
  have hp := (g.stage j).window hj le_rfl hj.le
  have hq := hp.1
  rw [← mul_comm ε 2,← div_div] at hq
  have he : S i y = R y :=
    ((g.stage i).foreign hji (by linarith only [hq,(g.stage j).width])).trans hp.2.1.symm
  exact (not_le.mpr hj ((g.le j y).trans_eq (hi.symm.trans he))).elim

theorem smooth : ContDiff ℝ ∞ T := by
  have hR := (g.stage leftFast).base.1.smooth
  rw [g.as_sum]
  exact hR.add (ContDiff.sum (fun i _ => (g.stage i).smooth.sub hR))

theorem tail : ∃ B, ∀ y, B ≤ |y| →
    T y = rightFast.τ/2/ε ∧ ∀ i, S i y = rightFast.τ/2/ε := by
  choose b hb using fun i => (g.stage i).tail
  obtain ⟨B,hB⟩ := Finite.exists_le b
  refine ⟨B,fun y hy => ?_⟩
  have he := fun i => hb i y ((hB i).trans hy)
  obtain ⟨i,hi⟩ := g.cover y
  exact ⟨hi.symm.trans (he i),he⟩

theorem window (i : Family) :
    (timingData i).time ε - η < t i ∧ |t i - (timingData i).time ε| < η := by
  have h₀ := mul_pos two_pos (g.stage i).delay
  have h₁ := mul_pos h₀ (g.stages i).1.1
  have h₂ := mul_lt_mul_of_pos_left (g.stages i).1.2 h₀
  rw [(g.stages i).2.1,finalTime,abs_lt]
  exact ⟨lt_add_of_pos_right _ h₁,by linarith only [h₁],by linarith only [h₂]⟩

theorem width : 0 < w/(8*ε) := by
  rw [← mul_comm ε 8,← div_div]
  exact div_pos (g.stage leftFast).width (by norm_num)

theorem flat (hy : |y - (timingData i).position ε| ≤ w/(4*ε)) :
    T y = t i ∧ S i y = t i ∧
    ∀ j, j ≠ i → S j y = (timingData i).time ε - η ∧ S j y < t i := by
  have he := ((g.stage i).plateau hy).trans (g.stages i).2.1.symm
  have h₁ (j) (hj : j ≠ i) : S j y = (timingData i).time ε - η := by
    apply (g.stage j).foreign hj.symm
    rw [← mul_comm ε 4,← div_div] at hy
    linarith only [hy,(g.stage i).width]
  refine ⟨?_,he,fun j hj => ⟨h₁ j hj,(h₁ j hj).trans_lt (g.window i).1⟩⟩
  obtain ⟨j,hj⟩ := g.cover y
  rcases eq_or_ne j i with rfl | hne
  · exact hj.symm.trans he
  exact (not_lt.mpr (g.le i y) (hj.symm.trans_lt
    ((h₁ j hne).trans_lt ((g.window i).1.trans_eq he.symm)))).elim

end Plateaus

theorem RayBand.near_center (b : RayBand T U ε η w 18) (hz : Below T z)
    (ht : |z.1 - (timingData i).time ε| ≤ η) (ha : |α U i z| ≤ 18) :
    |z.2 - (timingData i).position ε| < w/(8*ε) := by
  have hu := abs_sub_le (z.2 - (timingData i).position ε) (α U i z) 0
  rw [sub_zero,sub_zero] at hu
  linarith only [hu,b.position z hz i,ha,ht]

/-- The inverse label is conserved all the way back to the test slice.
No regularity of the solution on the roof is presumed. -/
theorem Plateaus.before (g : Plateaus ε η w R T θ t S) (b : RayBand T U ε η w 18)
    (hz : Below T z) (ha : |α U i z| ≤ 18) : z.1 < t i := by
  by_contra! hn
  let c := (timingData i).position ε
  have ht : 0 < t i :=
    ((g.stage i).base.2.positive c 0).trans_le
      (((g.stage i).base.1.plateau i c (by simpa [c] using (g.stage i).width.le)).trans_le
        (g.window i).1.le)
  have hs : t i ∈ Icc 0 z.1 := ⟨ht.le,hn⟩
  have hv := b.bg.velocity i
  let Y := PlaneFlow.ray (PlaneRays.speed U i) z
  have hb : Below T (t i,Y (t i)) := hv.below hz hs
  have he : α U i (t i,Y (t i)) = α U i z := hv.constant_label hz hs
  have hh : |Y (t i) - c| < w/(8*ε) :=
    b.near_center hb (g.window i).2.le (by rw [he]; exact ha)
  have hc : |Y (t i)-c| ≤ w/(4*ε) := by
    rw [← mul_comm ε 8,← div_div] at hh
    rw [← mul_comm ε 4,← div_div]
    linarith only [hh,(g.stage i).width]
  exact (show t i < T (Y (t i)) from hb.2).ne (g.flat hc).1.symm

/-- The actual cusp still has a full half-core around it. The label
criterion and the one-sided limit suffice to locate it. -/
theorem PlaneFormation.center (h : PlaneFormation ε η D r C T U t a x)
    (hr : r ≤ 1) (g : Plateaus ε η w R T θ t S) (b : RayBand T U ε η w 18)
    (i : Family) : |x i - (timingData i).position ε| ≤ w/(8*ε) := by
  have h₁ := (h.hit i).singular.1.snd_nhds
  have h₂ := (h₁.sub_const ((timingData i).position ε)).abs
  have ht := (g.window i).1
  apply le_of_tendsto h₂
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  have hs₀ : 0 ≤ s :=
    (by norm_num : (0:ℝ) ≤ 73).trans ((h.late i).trans hs.1.le)
  have hs' : |s - (timingData i).time ε| ≤ η := by
    have hu := (abs_lt.mp (g.window i).2).2
    exact abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2,hu]⟩
  have ha := h.attained i s _ ⟨hs₀,hs.2⟩ (h.label hr i)
  exact (b.near_center (i := i) ha.below hs' (by rw [ha.inverse]; exact h.label hr i)).le

/-- The smooth subgraphs have a common exterior value and cover the
whole joint graph. Each retains its plateau at exactly one of the four
singularities, while the other three have strictly lower height. -/
structure FamilyTops (ε : ℝ) (T : ℝ → ℝ) (t x : Family → ℝ)
    (S : Family → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (S i)
  positive : ∀ i y, 0 < S i y
  slope : ∀ i, Slope (S i)
  tail : ∀ i, ∃ B, ∀ y, B ≤ |y| → S i y = rightFast.τ/2/ε
  below : ∀ i y, S i y ≤ T y
  cover : ∀ y, ∃ i, S i y = T y
  contact : ∀ i, S i (x i) = t i
  flat : ∀ i, ∀ᶠ y in 𝓝 (x i), S i y = S i (x i)
  foreign : ∀ i j, j ≠ i → S i (x j) < t j

/-- Besides a covering by smooth roofs, the joint roof itself is smooth
and flat around all four contacts. -/
structure PlaneTops (ε : ℝ) (T : ℝ → ℝ) (U : PlaneRays.Profile) (t x : Family → ℝ) :
    Prop where
  before : ∀ z, Below T z → ∀ i, |α U i z| ≤ 18 → z.1 < t i
  smooth : ContDiff ℝ ∞ T
  positive : ∀ y, 0 < T y
  slope : Slope T
  upper : ∀ y, T y ≤ 2*leftFast.τ/ε
  horizon_bound : ∀ y, T y < horizon/ε
  tail : ∃ B, ∀ y, B ≤ |y| → T y = rightFast.τ/2/ε
  contact : ∀ i, T (x i) = t i
  flat : ∀ i, ∀ᶠ y in 𝓝 (x i), T y = T (x i)
  family : ∃ S, FamilyTops ε T t x S

theorem Plateaus.near (g : Plateaus ε η w R T θ t S)
    (hx : ∀ i, |x i - (timingData i).position ε| ≤ w/(8*ε))
    (i : Family) (hy : |y - x i| ≤ w/(8*ε)) :
    T y = t i ∧ S i y = t i ∧
      ∀ j, j ≠ i → S j y = (timingData i).time ε - η ∧ S j y < t i := by
  apply g.flat
  have he : w/(4*ε) = w/(8*ε) + w/(8*ε) := by ring
  exact (abs_sub_le _ (x i) _).trans ((add_le_add hy (hx i)).trans_eq he.symm)

theorem PlaneFormation.tops_of_band (h : PlaneFormation ε η D r C T U t a x)
    (hr : r ≤ 1) (g : Plateaus ε η w R T θ t S) (b : RayBand T U ε η w 18) :
    PlaneTops ε T U t x := by
  have hx := h.center hr g b
  have h₀ (i) := g.near hx i (y := x i) (by simpa using g.width.le)
  have flat (i) : ∀ᶠ y in 𝓝 (x i), T y = t i ∧ S i y = t i := by
    filter_upwards [Metric.ball_mem_nhds (x i) g.width] with y hy
    rw [Metric.mem_ball,Real.dist_eq] at hy
    exact ⟨(g.near hx i hy.le).1,(g.near hx i hy.le).2.1⟩
  obtain ⟨B,hB⟩ := g.tail
  exact ⟨fun _ hz _ ha => g.before b hz ha,g.smooth,h.regular.datum.positive,h.regular.slope,
    g.top,fun y => (g.top y).trans_lt (div_lt_div_of_pos_right (lt_add_one _) (g.stage leftFast).pos),
    ⟨B,fun _ hy => (hB _ hy).1⟩,fun i => (h₀ i).1,
    fun i => (flat i).mono (fun _ hy => hy.1.trans (h₀ i).1.symm),
    S,fun i => (g.stage i).smooth,fun i => (g.stage i).positive,fun i => (g.stage i).slope,
    fun i => (g.stage i).tail,g.le,g.cover,fun i => (h₀ i).2.1,
    fun i => (flat i).mono (fun _ hy => hy.2.trans (h₀ i).2.1.symm),
    fun i j hj => ((h₀ j).2.2 i hj.symm).2⟩

/-- All thresholds here are independent of the earlier graph, of the
four interpolation parameters, and of the solution. -/
theorem plane_tops_of_stages (hw : 0 < w) (η D : ℝ) (hr : r ≤ 1) (C : Family → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U t a x, PlaneFormation ε η D r C T U t a x →
      ∀ R θ S, Plateaus ε η w R T θ t S → PlaneTops ε T U t x := by
  filter_upwards [ray_band hw η 18] with ε hb T U t a x h R θ S g
  exact h.tops_of_band hr g (hb _ _ h.regular g.top)

/-- Inside the principal interval the chart exists on precisely the
half-open time interval with right endpoint t i. This refers to the
chosen regular region below T. -/
theorem PlaneTops.attained_iff (p : PlaneTops ε T U t x)
    (h : PlaneFormation ε η D r C T U t a x) (i : Family) {s b : ℝ} (hb : |b| ≤ 18) :
    Attained T U i s b ↔ s ∈ Ico 0 (t i) := by
  refine ⟨fun ha => ⟨ha.below.1,?_⟩,fun hs => h.attained i s b hs hb⟩
  exact p.before _ ha.below i (by rw [ha.inverse]; exact hb)

/-- The graphs selected once and for all are already regular subgraphs
of the same solution. Their union recovers every regular event. -/
theorem FamilyTops.regular (s : FamilyTops ε T t x S) (h : Regular T U ε)
    (i : Family) : Regular (S i) U ε :=
  h.restrict (s.slope i) (s.positive i) (s.below i)

theorem FamilyTops.below_iff (s : FamilyTops ε T t x S) :
    Below T z ↔ ∃ i, Below (S i) z := by
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := s.cover z.2
    exact ⟨i,hz.1,hz.2.trans_eq hi.symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨hi.1,hi.2.trans_le (s.below i _)⟩

/-- A lower bound on the scaled width suffices. The graphs themselves
and the width used in them may depend on the amplitude. -/
def WidePlateaus (ε η w₀ : ℝ) (T : ℝ → ℝ) (t : Family → ℝ) : Prop :=
  ∃ w ≥ w₀, ∃ R θ S, Plateaus ε η w R T θ t S

theorem plane_tops {w₀ : ℝ} (hw : 0 < w₀) (η D : ℝ) (hr : r ≤ 1) (C : Family → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U t a x, PlaneFormation ε η D r C T U t a x →
      WidePlateaus ε η w₀ T t → PlaneTops ε T U t x := by
  filter_upwards [ray_band hw η 18] with ε hb T U t a x h wide
  obtain ⟨w,hle,R,θ,S,g⟩ := wide
  have b := hb _ _ h.regular g.top
  have hε := (g.stage leftFast).pos
  refine h.tops_of_band hr g ⟨b.bg,fun z hz i => (b.position z hz i).trans_le ?_⟩
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hle (by positivity))

/-- Keep the width chosen by the construction until the ray estimate
has been applied. The resulting assertion has no extra width hypothesis. -/
def Horizontal (ε η : ℝ) (T : ℝ → ℝ) (U : PlaneRays.Profile) (t : Family → ℝ) :=
  ∀ (i : Family) (z : Point), Below T z → |z.1 - (timingData i).time ε| ≤ η →
    |α U i z| ≤ 18 → T z.2 = t i

theorem plane_formation_plateaus (hη : 0 < η) :
    ∃ (D r : ℝ) (C : Family → ℝ), 0 < D ∧ 0 < r ∧ r ≤ 1 ∧ (∀ i, 0 < C i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U t a x, PlaneFormation ε η D r C T U t a x ∧
        PlaneTops ε T U t x ∧ Horizontal ε η T U t := by
  obtain ⟨K,D,r,w,C,hK,hD,hr,hr',hw,hC,h⟩ := local_cusps hη
  refine ⟨D,r,C,hD,hr,hr',hC,?_⟩
  filter_upwards [h,PlaneEndpoint.four_formations C,ray_band hw η 18]
    with ε hl order roofs
  obtain ⟨R,hR,reach,loc⟩ := hl
  choose θ S V q using loc
  obtain ⟨U,j⟩ := join_plane (fun i => (q i).rays.regular) (fun i => (q i).bg)
  have hf (i) := j.formation (q i).reaches (q i).formation
  obtain ⟨a,x,hord,hit⟩ := order _ _ _ _ _ _ _ _ _ hf
  let t := fun i => finalTime i ε η (θ i)
  have g : Plateaus ε η w R (unionTop S) θ t S :=
    ⟨rfl,fun i => ⟨⟨(q i).parameter,(q i).interior⟩,rfl,(q i).rays.roof⟩⟩
  have form : PlaneFormation ε η D r C (unionTop S) U t a x :=
    ⟨j.regular,fun z hz => hK (j.bg.states _ hz),fun i => (q i).late,
      fun i _ _ hs hb => j.attained ((q i).rays.forward hs hb),hf,hord,hit,
      w,R,θ,S,hw,hR,reach,g.joint,g.stages⟩
  have b := roofs _ _ form.regular g.top
  refine ⟨_,_,_,_,_,form,form.tops_of_band hr' g b,?_⟩
  intro i z hz ht ha
  have hh := b.near_center (i := i) hz ht ha
  have he : w/(4*ε) = w/(8*ε)+w/(8*ε) := by ring
  exact (g.flat (i := i) (y := z.2) (by linarith only [hh,he,g.width])).1

theorem plane_formation_tops (hη : 0 < η) :
    ∃ (D r : ℝ) (C : Family → ℝ), 0 < D ∧ 0 < r ∧ r ≤ 1 ∧ (∀ i, 0 < C i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U t a x, PlaneFormation ε η D r C T U t a x ∧
        PlaneTops ε T U t x := by
  obtain ⟨D,r,C,hD,hr,hr',hC,h⟩ := plane_formation_plateaus hη
  refine ⟨D,r,C,hD,hr,hr',hC,?_⟩
  filter_upwards [h] with ε he
  obtain ⟨T,U,t,a,x,hf,ht,-⟩ := he
  exact ⟨T,U,t,a,x,hf,ht⟩

end MHDFourCusp.Regional
end
