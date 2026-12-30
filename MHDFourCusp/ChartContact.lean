import MHDFourCusp.IncomingChart

/-!
# The cubic contact in the smooth incoming chart

The smooth traces and the first-contact theorem may choose different
extensions beyond the terminal time. We first identify the limiting
spacing and its one-sided time derivative on the singular ray. The
uniqueness of the zero of the terminal spacing then identifies the
label in the cubic expansion. On an open label interval the two terminal
position maps agree by uniqueness of the incoming limits. Hence their
label derivatives agree to every order.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized PlaneRays Regional Set Filter Topology
open scoped ContDiff

structure Contact (i : Family) (U : Field) (l t b x : ℝ) (ch : Chart i U l t b) : Prop where
  point : ch.position 0 0 (t,b) = x
  zero : ch.position 1 0 (t,b) = 0
  stationary : ch.position 2 0 (t,b) = 0
  curvature : 0 < ch.position 3 0 (t,b)
  compression : ch.position 1 1 (t,b) < 0
  monotone : ∃ I ∈ 𝓝 b, I ⊆ inner b ∧ StrictMonoOn (fun y => ch.position 0 0 (t,y)) I
  cubic : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 b,
    |ch.position 0 0 (t,y) - x - ch.position 3 0 (t,b)/6*(y-b)^3| ≤ M*|y-b|^4

variable {i : Family} {U : Field} {l t b y z ε η D r c : ℝ}
  {C τ a x : Family → ℝ} {T : ℝ → ℝ}

namespace Chart

variable (ch : Chart i U l t b)

/-- The compression coefficient is the product of the terminal genuine
nonlinearity and the rescaled principal amplitude in this very chart. -/
theorem hit_data (hit : PlaneEndpoint.Hit i 1 η r ε t c U (X U i) b z) :
    ch.position 0 0 (t,b) = z ∧ ch.position 1 0 (t,b) = 0 ∧
    ch.state (t,b) ∈ oblique ∧ ch.main (t,b) ≠ 0 ∧
    ch.position 1 1 (t,b) = genuine i (ch.state (t,b)) * ch.main (t,b) ∧
    ch.position 1 1 (t,b) < 0 ∧
    |ch.position 1 1 (t,b) + ε*(timingData i).k| ≤ c*ε^2 := by
  obtain ⟨J,Y,v,G,A,u,w,hp,_,hc,_,hg,hi⟩ := hit.trace
  have hx : ch.position 0 0 (t,b) = z := tendsto_nhds_unique
    (ch.trajectory.limit ch.start (middle b) 0 0) hit.singular.1.snd_nhds
  have h₀ : ch.position 1 0 (t,b) = 0 :=
    tendsto_nhds_unique (ch.trajectory.limit ch.start (middle b) 1 0) hi.vanishes
  have hu := tendsto_nhds_unique (ch.value.limit ch.start (middle b)) hi.value
  have hv := tendsto_nhds_unique (ch.strong.limit ch.start (middle b)) hi.main
  have he : (fun s => ch.position 1 0 (s,b)) =ᶠ[𝓝[≤] t] fun s => J s b := by
    filter_upwards [Ioc_mem_nhdsLE ch.start] with s hs
    rcases hs.2.eq_or_lt with rfl|hlt
    · exact h₀.trans hc.zero.symm
    rw [hp.spacing s hlt]
    exact ch.trajectory.eq 1 0 (show (s,b) ∈ past l t b from ⟨⟨hs.1,hlt⟩,middle b⟩)
  have hd : ch.position 1 1 (t,b) = G t b * v t b :=
    UniqueDiffWithinAt.eq_deriv (Iic t) (uniqueDiffOn_Iic t t (mem_Iic.mpr le_rfl))
      (ch.trajectory.top_time_derivative ch.start (middle b) 1 0)
      (hc.slope.congr_of_eventuallyEq he (h₀.trans hc.zero.symm))
  rw [hu,hv,hd]
  exact ⟨hx,h₀,hi.dom,hi.nonzero,by rw [hg],hc.negative,hc.slope_error⟩

/-- Identify all label derivatives by equality of the terminal maps
on a neighborhood. -/
theorem top_jet {Y : ℝ → ℝ}
    (he : (fun y => ch.position 0 0 (t,y)) =ᶠ[𝓝 b] Y) (k : ℕ) :
    ch.position k 0 (t,b) = iteratedDeriv k Y b :=
  (ch.trajectory.iterated_label (right_mem_Ioc.mpr ch.start) (middle b) k 0).symm.trans
    (he.iteratedDeriv_eq k)

theorem top_eq {Y : FirstContact.Scalar} {I : Set ℝ}
    (hc : ContinuousOn (Function.uncurry Y) (Icc l t ×ˢ I))
    (hp : ∀ s < t, Y s = Function.curry (X U i) s) (hy : y ∈ I) (hi : y ∈ inner b) :
    ch.position 0 0 (t,y) = Y t y := by
  have hv : Tendsto (fun s : ℝ => (s,y)) (𝓝[<] t) (𝓝[Icc l t ×ˢ I] (t,y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (show Tendsto id (𝓝[<] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk_nhds
        tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsLT ch.start] with s hs
    exact ⟨Ioo_subset_Icc_self hs,hy⟩
  have hl := hc (t,y) ⟨right_mem_Icc.mpr ch.start.le,hy⟩
  refine tendsto_nhds_unique_of_eventuallyEq (ch.trajectory.limit ch.start hi 0 0)
    (hl.tendsto.comp hv) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (congrFun (hp s hs) y).symm

end Chart

/-- The cubic coefficient comes with the same quantitative error as
the second label derivative of the limiting spacing. -/
theorem contact_estimate (h : Ready ε η D r C T U τ a x) (i : Family)
    (ch : Chart i U ((timingData i).time ε - η) (τ i) (a i)) :
    Contact i U ((timingData i).time ε - η) (τ i) (a i) (x i) ch ∧
      |ch.position 3 0 (τ i,a i) - (timingData i).curvature| ≤ C i * ε := by
  obtain ⟨J,Y,v,G,A,b,u,w,hp,_,reg,hc,_,_,_,_,_,_,mono,_,h₂,h₃,positive,M,hM,cubic⟩ :=
    h.formation.formation i
  obtain ⟨hx,h₀,_,_,_,hd,_⟩ := ch.hit_data (h.formation.hit i)
  have ha : a i ∈ Ioo (firstLabel i-r) (firstLabel i+r) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hit,_⟩ := (h.formation.hit i).trace
    exact hit.interior
  have ha' := Ioo_subset_Icc_self ha
  have hz : J (τ i) (a i) = 0 := by
    have hj := reg.base.vertical ha' _ (right_mem_Icc.mpr ch.start.le)
    have hj' := hj.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT ch.start) Ioo_subset_Icc_self)
    refine Eq.trans ?_ h₀
    refine tendsto_nhds_unique_of_eventuallyEq hj'.tendsto
      (ch.trajectory.limit ch.start (middle (a i)) 1 0) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact congrFun (hp.spacing s hs) (a i)
  have hab : a i = b := hc.unique _ ha' hz
  subst b
  let I := Ioo (firstLabel i-r) (firstLabel i+r) ∩ inner (a i)
  have hI : I ∈ 𝓝 (a i) :=
    inter_mem (isOpen_Ioo.mem_nhds ha) (isOpen_Ioo.mem_nhds (middle _))
  have he : EqOn (fun y => ch.position 0 0 (τ i,y)) (Y (τ i)) I :=
    fun _ hy => ch.top_eq reg.base.closedX hp.position (Ioo_subset_Icc_self hy.1) hy.2
  have germ : (fun y => ch.position 0 0 (τ i,y)) =ᶠ[𝓝 (a i)] Y (τ i) :=
    eventually_of_mem hI fun _ hy => he hy
  have e₂ : ch.position 2 0 (τ i,a i) = deriv (deriv (Y (τ i))) (a i) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using ch.top_jet germ 2
  have e₃ : ch.position 3 0 (τ i,a i) = deriv (deriv (deriv (Y (τ i)))) (a i) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using ch.top_jet germ 3
  have h₃' := e₃.trans h₃
  refine ⟨⟨hx,h₀,e₂.trans h₂,e₃.symm ▸ positive,hd,?_,?_⟩,by rw [h₃']; exact hc.curvature⟩
  · exact ⟨I,hI,inter_subset_right,(mono.mono (fun _ hy => Ioo_subset_Icc_self hy.1)).congr he.symm⟩
  · refine ⟨M,hM,?_⟩
    have ht : x i = Y (τ i) (a i) := hx.symm.trans germ.self_of_nhds
    filter_upwards [hI] with y hy
    rw [show ch.position 0 0 (τ i,y) = Y (τ i) y from he hy,ht,h₃']
    exact cubic y hy.1

theorem contact (h : Ready ε η D r C T U τ a x) (i : Family)
    (ch : Chart i U ((timingData i).time ε - η) (τ i) (a i)) :
    Contact i U ((timingData i).time ε - η) (τ i) (a i) (x i) ch :=
  (contact_estimate h i ch).1

end MHDFourCusp.Terminal
end
