import FullCuspTests

/-!
# The unreduced test on each physical clock

The estimates in the ordinary physical coordinates give the quantitative
test on the last time slice in the sine chart. In particular the convexity
hypothesis needed by the implicit argument follows from compactness of
the label interval and strict room in the lower curvature bound.
-/
namespace Cusp.FullSine
noncomputable section

open Set Filter FullCover FullLeaves FullLeaves.Well FullSchur
open FullAtlas FullAtlas.Cuts
open scoped Topology

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} {G : Geometry g} {h : PlaneControl G}
  {f : ι → X → ℝ} {C K : ℝ}

theorem convex_germ {J : W → ℝ} {r k : ℝ} {x : Well.Space}
    (hr : 0 < r) (hk : 0 < k)
    (smooth : ∀ a ∈ Icc (-r) r, ContDiffAt ℝ 2 J (x,a))
    (edge : Ja J (x,-r) < 0 ∧ 0 < Ja J (x,r))
    (lower : ∀ a ∈ Icc (-r) r, k < hess J (x,a) (vertical Well.Space) (vertical Well.Space)) :
    ∀ᶠ v in 𝓝 x, ConvexFiber J r k v := by
  let vert := vertical Well.Space
  let good := {p : W | ContDiffAt ℝ 2 J p ∧ k < hess J p vert vert}
  have near : ({x} : Set Well.Space) ×ˢ Icc (-r) r ⊆ interior good := by
    rintro ⟨y,a⟩ ⟨(hy : y = x),ha⟩
    subst y
    have c := smooth a ha
    have hc : ContinuousAt (fun p => hess J p vert vert) (x,a) := by
      have sd := (c.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)
      have hess2 : ContDiffAt ℝ 0 (fun p => hess J p vert vert) (x,a) :=
        (sd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
      exact hess2.continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    exact (c.eventually (by simp)).and (hc.eventually (lt_mem_nhds (lower a ha)))
  obtain ⟨u,v,hu,_,hx,hv,ok⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior near
  have line (a : ℝ) (ha : a ∈ Icc (-r) r) :
      ContinuousAt (fun p => Ja J (p,a)) x :=
    (Ja_derivative (smooth a ha)).continuousAt.comp (x := x) (f := fun p => (p,a))
      (continuousAt_id.prodMk continuousAt_const)
  have lr := neg_le_self hr.le
  filter_upwards [hu.mem_nhds (hx (mem_singleton x)),
    (line (-r) (left_mem_Icc.mpr lr)).eventually (gt_mem_nhds edge.1),
    (line r (right_mem_Icc.mpr lr)).eventually (lt_mem_nhds edge.2)] with y hy hl hh
  have inner (a : ℝ) (ha : a ∈ Icc (-r) r) : (y,a) ∈ good :=
    interior_subset (ok ⟨hy,hv ha⟩)
  exact ⟨hr,hk,⟨hl,hh⟩,fun a ha => (inner a ha).1,fun a ha => (inner a ha).2.le⟩

def arc (z : Z) : Angles := fun i => Real.arcsin (coord z i)

theorem arc_coord {z : Z} (hz : inWell z) : coords (arc z) = z := by
  have h (i : Fin 2) : Real.sin (arc z i) = coord z i :=
    Real.sin_arcsin (abs_lt.mp (open_angle hz i)).1.le (abs_lt.mp (open_angle hz i)).2.le
  simp [coords,h,coord]

theorem arc_H {z : Z} (hz : inWell z) (κ : ℝ) (s : Slope → ℝ) (p : Slope) :
    H κ (s p) p z = height (qCos κ) vSin s p (arc z) := by
  have h (i : Fin 2) : Real.sin (arc z i) = coord z i :=
    Real.sin_arcsin (abs_lt.mp (open_angle hz i)).1.le (abs_lt.mp (open_angle hz i)).2.le
  have c (i : Fin 2) : Real.cos (arc z i) = cap (coord z i) := Real.cos_arcsin _
  simp [H,height,FullCover.rate,qCos,FullCover.dot,h,c,coord,mul_comm]

theorem sine_one (y : Angles) (x : W) :
    sine y 1 x = (x.1.1,y+arc x.1.2,x.2) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  simp [sine,arc]

theorem principal {z : Angles} (hz : ∀ i, 1/5 ≤ Real.cos (z i)) :
    ∀ i, ∃ n : ℤ, (n:ℝ)*(2*Real.pi) = z i - arc (coords z) i := by
  intro i
  have eq : coord (coords z) i = Real.sin (z i) := by
    revert i
    rw [Fin.forall_fin_two]
    simp [coord,coords]
  apply (Real.cos_eq_one_iff _).mp
  have cap' : Real.sqrt (1-Real.sin (z i)^2) = Real.cos (z i) := by
    rw [show 1-Real.sin (z i)^2 = Real.cos (z i)^2 by linarith only [Real.sin_sq_add_cos_sq (z i)]]
    exact Real.sqrt_sq (by linarith only [hz i])
  rw [Real.cos_sub,arc,eq,Real.cos_arcsin,cap',
    Real.sin_arcsin (Real.neg_one_le_sin _) (Real.sin_le_one _)]
  linarith only [Real.sin_sq_add_cos_sq (z i)]

theorem arc_periodic (F : Angles → ℝ)
    (per : ∀ j, Function.Periodic F ((2*Real.pi) • (Pi.single j 1 : Angles)))
    (y z : Angles) (hz : ∀ i, 1/5 ≤ Real.cos (z i)) :
    F (y+arc (coords z)) = F (y+z) := by
  choose n hn using principal hz
  let v (j : Fin 2) := n j • ((2*Real.pi) • (Pi.single j 1 : Angles))
  have eq : y+arc (coords z) = y+z-v 0-v 1 := by
    ext i
    revert i
    rw [Fin.forall_fin_two]
    constructor <;> norm_num [v,Pi.single_apply] <;> linarith only [hn 0,hn 1]
  rw [eq,((per 1).zsmul (n 1)).sub_eq,((per 0).zsmul (n 0)).sub_eq]

/-- At a fixed point of the sine chart all vertical labels still use
the same physical time. -/
theorem Ja_eq {J : W → ℝ} {z : Well.Space} (i : ι) (y : Angles) (t : ℝ)
    (live : t ∈ Icc g.b (g.H i y))
    (value : ∀ a ∈ Icc (-g.R) g.R, J (z,a) = g.P i 1 t y a)
    {a : ℝ} (ha : a ∈ Ioo (-g.R) g.R) (smooth : ContDiffAt ℝ 2 J (z,a)) :
    Ja J (z,a) = g.P i 2 t y a := by
  have line : HasDerivAt (fun u : ℝ => (z,u)) (vertical Well.Space) a :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have eq : g.P i 1 t y =ᶠ[𝓝 a] (fun u => J (z,u)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with u hu
    exact (value _ (Ioo_subset_Icc_self hu)).symm
  have rate : HasDerivAt (fun u => J (z,u)) (Ja J (z,a)) a :=
    (smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ line
  exact (rate.congr_of_eventuallyEq eq).unique (g.pjet i 1 (by decide) y t live a ha)

theorem Jaa_eq {J : W → ℝ} {z : Well.Space} (i : ι) (y : Angles) (t : ℝ)
    (live : t ∈ Icc g.b (g.H i y))
    (value : ∀ a ∈ Icc (-g.R) g.R, J (z,a) = g.P i 1 t y a)
    {a : ℝ} (ha : a ∈ Ioo (-g.R) g.R) (smooth : ContDiffAt ℝ 2 J (z,a)) :
    hess J (z,a) (vertical Well.Space) (vertical Well.Space) = g.P i 3 t y a := by
  have line : HasDerivAt (fun u : ℝ => (z,u)) (vertical Well.Space) a :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have eq : g.P i 2 t y =ᶠ[𝓝 a] (fun u => Ja J (z,u)) := by
    have cont : Continuous (fun u : ℝ => (z,u)) := continuous_const.prodMk continuous_id
    filter_upwards [isOpen_Ioo.mem_nhds ha,
      (cont.tendsto a).eventually (smooth.eventually (by simp))] with u hu hs
    exact (Ja_eq i y t live value hu hs).symm
  have rate : HasDerivAt (fun u => Ja J (z,u))
      (hess J (z,a) (vertical Well.Space) (vertical Well.Space)) a :=
    (Ja_derivative smooth).comp_hasDerivAt _ line
  exact (rate.congr_of_eventuallyEq eq).unique (g.pjet i 2 (by decide) y t live a ha)

namespace Tests

variable (d : Tests h f K C)
include d

theorem top (i : ι) (y : Angles) (q : Well.Space)
    (hz : inWell q.2) (ht : q.1 = g.H i (y+arc q.2)) :
    TopTest G (f i ∘ sine y 1) q K ((584*(C+K*h.width))*h.ε) G.a := by
  let a := y+arc q.2
  have live : g.H i a ∈ Icc g.b (g.H i a) := ⟨(g.high' i a).le,le_rfl⟩
  have atx (x : ℝ) : sine y 1 (q,x) = (g.H i a,a,x) := by
    rw [sine_one]
    exact Prod.ext ht rfl
  have val (x : ℝ) (hx : x ∈ Icc (-g.R) g.R) :
      (f i ∘ sine y 1) (q,x) = g.P i 1 (g.H i a) a x := by
    rw [Function.comp_apply,atx]
    exact d.eq _ _ _ live _ hx
  have phys (x : ℝ) (hx : x ∈ Icc (-G.r) G.r) :
      Physical (f i) (sine y 1 (q,x)) K ((C+K*h.width)*h.ε) G.a := by
    rw [atx]
    exact d.physical _ _ hx
  have smooth (x : ℝ) (hx : x ∈ Icc (-G.r) G.r) :
      ContDiffAt ℝ 2 (f i ∘ sine y 1) (q,x) :=
    (phys x hx).smooth.comp (q,x) (chart_smooth hz y 1)
  refine ⟨convex_germ G.rad G.convex smooth ?_ ?_,?_,?_,?_⟩
  · have l := left_mem_Icc.mpr (neg_le_self G.rad.le)
    have r := right_mem_Icc.mpr (neg_le_self G.rad.le)
    rw [Ja_eq i a _ live val (G.restrict l) (smooth _ l),
      Ja_eq i a _ live val (G.restrict r) (smooth _ r)]
    exact G.ends i a _ live
  · intro x hx
    rw [Jaa_eq i a _ live val (G.restrict hx) (smooth _ hx)]
    linarith only [G.convex,d.room i a x hx]
  · intro x hx
    have ha := Ioo_subset_Icc_self (G.restrict hx)
    rw [val x ha]
    exact g.nonnegative i a x ha
  · intro x hx
    exact (phys x hx).compression hz
  · intro x hx
    have r₁ : ∀ j, |(1 : Angles) j| ≤ 1 := by simp
    have b := (phys x hx).raw r₁ hz
    rw [show cost 1 = 584 by norm_num [cost],← mul_assoc (584 : ℝ)] at b
    exact b

theorem raw (i : ι) (y : Angles) (κ : ℝ) (s : Slope → ℝ) (p : Slope)
    (clock : ∀ z, g.H i (y+z) = height (qCos κ) vSin s p z)
    (periodic : ∀ t x j, Function.Periodic (fun a => f i (t,a,x))
      ((2*Real.pi) • (Pi.single j 1 : Angles))) :
    ∃ J : Well.Space × ℝ → ℝ,
      (∀ z : Angles, (∀ i, 1/5 ≤ Real.cos (z i)) → ∀ x ∈ Icc (-G.r) G.r,
       J ((g.H i (y+z),Well.coords z),x) =
         g.P i 1 (g.H i (y+z)) (y+z) x) ∧
      ∀ z, Well.inWell z → TopTest G J (Well.point κ (s p) p z) K
        ((584*(C+K*h.width))*h.ε) G.a := by
  refine ⟨f i ∘ sine y 1,?_,?_⟩
  · intro z hz x hx
    have live : g.H i (y+z) ∈ Icc g.b (g.H i (y+z)) :=
      ⟨(g.high' i _).le,le_rfl⟩
    rw [Function.comp_apply,sine_one]
    exact (arc_periodic (fun a => f i (g.H i (y+z),a,x)) (periodic _ _) y z hz).trans
      (d.eq _ _ _ live _ (Ioo_subset_Icc_self (G.restrict hx)))
  · intro z hz
    apply d.top i y _ hz
    exact (arc_H hz κ s p).trans (clock _).symm

end Tests
end
end Cusp.FullSine

#print axioms Cusp.FullSine.Tests.raw
