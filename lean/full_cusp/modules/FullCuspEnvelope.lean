import FullCuspTests

/-!
# Tangency of the clocks

Fix a point and one clock touching there. At nearby points the difference
between the highest physical time and this clock is bounded by the top
spacing of this clock at the *original* terminal label, divided by the
compression rate. That function has a minimum zero and is smooth. The
time gap is therefore first-order negligible. The derivative of the
highest time is that of the fixed clock, even when the clock selected by
the cover changes. A uniform slope in the label gives the same result
for the stationary label.
-/
namespace Cusp.FullSine
noncomputable section
open Set Filter Asymptotics FullCover FullLeaves FullAtlas FullAtlas.Cuts
open scoped Topology ContDiff

theorem derivative_transfer {y : Angles} {u v w : Angles → ℝ} {L : Angles →L[ℝ] ℝ}
    (dv : HasFDerivAt v L y) (same : u y = v y)
    (small : w =o[𝓝 y] (fun z => z-y)) (M : ℝ)
    (compare : ∀ z, |u z-v z| ≤ M*|w z|) : HasFDerivAt u L y := by
  have bound : (fun z => u z - v z) =O[𝓝 y] w := by
    apply IsBigO.of_bound M
    exact Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using compare z)
  have rest : (fun z => v z - v y - L (z-y)) =o[𝓝 y] (fun z => z-y) := dv.isLittleO
  apply HasFDerivAtFilter.of_isLittleO
  convert (bound.trans_isLittleO small).add rest using 1
  ext z
  rw [same]
  ring

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} {G : Geometry g} {h : PlaneControl G}
  {f : ι → X → ℝ} {C K : ℝ}

namespace Tests
variable (d : Tests h f K C) (v : g.Covered) (clock : ∀ i, ContDiff ℝ 1 (g.H i))

def branch (G : Geometry g) (i : ι) (y : Angles) := (G.strip i).A (g.H i y) y

theorem cap_mem (g : Cuts ι 2 E) (i : ι) (y : Angles) :
    g.H i y ∈ Icc g.b (g.H i y) := ⟨(g.high' i y).le,le_rfl⟩

theorem branch_inside (G : Geometry g) (i : ι) (y : Angles) :
    branch G i y ∈ Ioo (-G.r) G.r :=
  ((G.strip i).A_root ((G.strip i).top_mem y)).1

theorem branch_mem (G : Geometry g) (i : ι) (y : Angles) :
    branch G i y ∈ Icc (-G.r) G.r := Ioo_subset_Icc_self (branch_inside G i y)

theorem branch_zero (G : Geometry g) (i : ι) (y : Angles) :
    g.P i 2 (g.H i y) y (branch G i y) = 0 :=
  (G.strip i).stationary ((G.strip i).top_mem y)

theorem spacing_zero (G : Geometry g) (y : Angles) :
    g.P (pick v y) 1 (T v y) y (branch G (pick v y) y) = 0 := by
  obtain ⟨a,ha,hz⟩ := pick_zero v y
  exact G.reduced_contact _ _ _ ha hz

theorem branch_eq (G : Geometry g) (y : Angles) :
    branch G (pick v y) y = (chart v).center y := by
  have ha := Ioo_subset_Icc_self (G.restrict (branch_mem G (pick v y) y))
  apply (chart v).unique y _ ha
  change pos v _ _ _ _ = _
  rw [pos_eq v 1 y (T v y) (cap_mem g (pick v y) y) _ ha]
  exact spacing_zero v G y

theorem center_mem (G : Geometry g) (y : Angles) :
    (chart v).center y ∈ Icc (-G.r) G.r := by
  rw [← branch_eq v G]
  exact branch_mem G _ y

theorem center_zero (G : Geometry g) (y : Angles) :
    g.P (pick v y) 2 (T v y) y ((chart v).center y) = 0 := by
  rw [← branch_eq v G]
  exact branch_zero G _ _

include d

theorem gap_est (i : ι) (z : Angles) {a : ℝ} (ha : a ∈ Icc (-G.r) G.r) :
    G.a * (T v z - g.H i z) ≤ f i (g.H i z,z,a) := by
  let j := pick v z
  have h₁ : g.H i z ∈ Icc g.b (g.H j z) := ⟨(g.high' i z).le,le_top v i z⟩
  have h₂ := cap_mem g j z
  have h₃ := Ioo_subset_Icc_self (G.restrict ha)
  rw [d.eq _ _ _ (cap_mem g i z) _ h₃,g.P_eq i j z 1 (by decide) _ (cap_mem g i z) h₁ a h₃]
  exact ((G.strip j).increment (y := z) h₁ h₂ h₁.2 ha).1.trans
    (sub_le_self _ (g.nonnegative j z _ h₃))

include clock

theorem gap (y : Angles) :
    (fun z => T v z - g.H (pick v y) z) =o[𝓝 y] (fun z => z-y) := by
  let i := pick v y
  let a := branch G i y
  let F (z : Angles) := f i (g.H i z,z,a)
  have ha : a ∈ Icc (-G.r) G.r := branch_mem G i y
  have eq : F y = 0 :=
    (d.eq _ _ _ (cap_mem g i y) _ (Ioo_subset_Icc_self (G.restrict ha))).trans
      (spacing_zero v G y)
  have lo (z : Angles) : G.a * (T v z - g.H i z) ≤ F z := d.gap_est v i z ha
  have pos (z : Angles) : 0 ≤ F z :=
    (mul_nonneg G.slow.le (sub_nonneg.mpr (le_top v i z))).trans (lo z)
  have minimum : IsLocalMin F y := Eventually.of_forall (fun z => eq.trans_le (pos z))
  have reg := (d.control i y _ (cap_mem g i y) _ (G.restrict ha)).1
  have path : DifferentiableAt ℝ (fun z => (g.H i z,z,a)) y :=
    ((clock i).differentiable le_rfl y).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have p : DifferentiableAt ℝ F y := (reg.differentiableAt (by norm_num)).comp y path
  have small : F =o[𝓝 y] (fun z => z-y) := by
    have rem : (fun z => F z-F y-fderiv ℝ F y (z-y)) =o[𝓝 y] (fun z => z-y) :=
      p.hasFDerivAt.isLittleO
    simpa only [eq,minimum.fderiv_eq_zero,ContinuousLinearMap.zero_apply,sub_zero] using rem
  refine IsBigO.trans_isLittleO (IsBigO.of_bound G.a⁻¹ ?_) small
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pos z),
    abs_of_nonneg (sub_nonneg.mpr (le_top v i z)),le_inv_mul_iff₀ G.slow]
  exact lo z

theorem tangency (y : Angles) : HasFDerivAt (T v) (fderiv ℝ (g.H (pick v y)) y) y := by
  apply derivative_transfer (u := T v) ((clock (pick v y)).differentiable le_rfl y).hasFDerivAt rfl
    (d.gap v clock y) 1
  intro z
  rw [one_mul]

theorem time_diff : Differentiable ℝ (T v) := fun y => (d.tangency v clock y).differentiableAt

omit d clock in
theorem branch_lower (G : Geometry g) (i : ι) (y : Angles) {a : ℝ} (ha : a ∈ Icc (-G.r) G.r) :
    G.k * |a - branch G i y| ≤ |g.P i 2 (g.H i y) y a| := by
  have hp (x : ℝ) (hx : x ∈ Icc (-G.r) G.r) :=
    g.pjet i 2 (by decide) y _ (cap_mem g i y) x (G.restrict hx)
  have q := FromGraph.branch_lower hp (fun x hx => (G.bend i y _ (cap_mem g i y) x hx).1)
    ha (branch_mem G i y)
  rw [branch_zero G i y,sub_zero] at q
  exact q

omit d clock in
theorem branch_cont (G : Geometry g) (i : ι) (y : Angles) :
    ContinuousAt (branch G i) y := by
  have ct : Continuous (fun z => g.P i 2 (g.H i z) z (branch G i y)) :=
    (g.cP i 2 (by decide)).comp ((g.cH i).prodMk (continuous_id.prodMk continuous_const))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (ct.tendsto y) (G.k*ε) (mul_pos G.convex hε)]
    with z hz
  rw [Real.dist_eq,branch_zero G i y,sub_zero] at hz
  rw [dist_comm,Real.dist_eq]
  exact lt_of_mul_lt_mul_left ((branch_lower G i z (branch_mem G i y)).trans_lt hz) G.convex.le

omit clock in
theorem vertical (i : ι) (y : Angles) (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    fderiv ℝ (f i) (g.H i y,y,a) ea = g.P i 2 (g.H i y) y a := by
  have line : HasDerivAt (fun u => (g.H i y,y,u)) ea a :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have c := (d.control i y _ (cap_mem g i y) a ha).1
  have der := (c.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ line
  apply HasDerivAt.unique _ (g.pjet i 1 (by decide) y _ (cap_mem g i y) _ ha)
  apply der.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ha] with u hu
  exact (d.eq i y _ (cap_mem g i y) _ (Ioo_subset_Icc_self hu)).symm

theorem branch_smooth (i : ι) (y : Angles) :
    ContDiffAt ℝ 1 (branch G i) y := by
  let a := branch G i y
  let F (q : Angles × ℝ) := fderiv ℝ (f i) (g.H i q.1,q.1,q.2) ea
  have ha : a ∈ Ioo (-g.R) g.R := G.restrict (branch_mem G i y)
  have reg := (d.control i y _ (cap_mem g i y) _ ha).1
  have smooth : ContDiffAt ℝ 1 F (y,a) := by
    have path : ContDiffAt ℝ 1 (fun q : Angles × ℝ => (g.H i q.1,q.1,q.2)) (y,a) :=
      ((clock i).contDiffAt.comp _ contDiffAt_fst).prodMk
        (contDiffAt_fst.prodMk contDiffAt_snd)
    have der := (reg.fderiv_right (m := 1) le23).comp (y,a)
      (f := fun q : Angles × ℝ => (g.H i q.1,q.1,q.2)) path
    exact der.clm_apply contDiffAt_const
  have line : HasDerivAt (fun u => F (y,u)) (g.P i 3 (g.H i y) y a) a := by
    apply (g.pjet i 2 (by decide) y _ (cap_mem g i y) a ha).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ha] with u hu
    exact d.vertical i y u hu
  have root (z : Angles) : F (z,branch G i z) = 0 :=
    (d.vertical i z _ (G.restrict (branch_mem G i z))).trans (branch_zero G i z)
  obtain ⟨B,hB,_,near⟩ := implicit_zero (by exact le_rfl) smooth line
    (g.curvature i y a ha).ne' (root y)
  have path : ContinuousAt (fun z => (z,branch G i z)) y :=
    continuousAt_id.prodMk (branch_cont G i y)
  apply hB.congr_of_eventuallyEq
  filter_upwards [path.eventually near] with z hz
  exact (hz (root z)).symm

omit d clock in
theorem branch_gap (G : Geometry g) (i : ι) (y : Angles) :
    |(chart v).center y - branch G i y| ≤
      (g.C / G.k) * |T v y - g.H i y| := by
  let j := pick v y
  let a := (chart v).center y
  have h₁ : g.H i y ∈ Icc g.b (g.H j y) := ⟨(g.high' i y).le,le_top v i y⟩
  have ha := center_mem v G y
  have hc := Ioo_subset_Icc_self (G.restrict ha)
  have q := branch_lower G i y ha
  rw [g.P_eq i j y 2 (by decide) _ (cap_mem g i y) h₁ _ hc] at q
  have lp := g.lipP j 2 (by decide) y a hc _ h₁ (T v y) (cap_mem g j y)
  rw [dist_comm (g.H i y) (T v y),Real.dist_eq,Real.dist_eq] at lp
  have zero : g.P j 2 (T v y) y a = 0 := center_zero v G y
  rw [zero,sub_zero] at lp
  rw [div_mul_eq_mul_div,le_div_iff₀ G.convex,mul_comm]
  exact q.trans lp

theorem center_diff : Differentiable ℝ (chart v).center := by
  intro y
  have d₀ := (d.branch_smooth clock (pick v y) y).differentiableAt le_rfl
  exact (derivative_transfer (u := (chart v).center) d₀.hasFDerivAt (branch_eq v G y).symm
    (d.gap v clock y) (g.C/G.k) (branch_gap v G (pick v y))).differentiableAt

end Tests
end
end Cusp.FullSine

#print axioms Cusp.FullSine.Tests.time_diff
#print axioms Cusp.FullSine.Tests.center_diff
