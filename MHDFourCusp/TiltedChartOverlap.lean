import MHDFourCusp.TiltedChartDomain

/-!
# Overlap of charts with different tilted clocks

The two positions start at the same point of a pressure label. At a
meeting the coordinate identities have the same additive constant,
since the Cartesian solution germs and the pressure rows agree. A
one-dimensional Rolle argument gives uniqueness in a neighborhood,
and connectedness propagates the agreement in *physical* time. There
is no global injectivity or compatibility assumption on the two charts.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart D db HasD label)
open Divergence (dt)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q q' : Chart}
  {z : Strip.Point 2} {a τ τ' v v' t : ℝ}

/-- Only the longitudinal line segment between the two points is
tested; positivity far away from a meeting is irrelevant. -/
private theorem normal_injective {f : Point → ℝ} {U : Set Point} {p p' : Point} {r : ℝ}
    (conv : Convex ℝ U) (hp : p ∈ U) (hp' : p' ∈ U)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ f x ∧ 0 < D db f x)
    (along : p'-p = r • db) (same : f p = f p') : r = 0 := by
  let γ := fun s : ℝ => p + s • (p'-p)
  have path (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : γ s ∈ U := by
    have hc := conv hp hp' (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    rw [sub_smul,one_smul] at hc
    unfold γ
    rw [smul_sub,← add_sub_assoc,add_sub_right_comm]
    exact hc
  have der (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (f ∘ γ) (r*D db f (γ s)) s := by
    have dγ : HasDerivAt γ (p'-p) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (p'-p)).const_add p
    have h := (hd _ (path s hs)).1.hasFDerivAt.comp_hasDerivAt s dγ
    rw [along,map_smul,smul_eq_mul] at h
    exact h
  have eq : (f ∘ γ) 0 = (f ∘ γ) 1 := by simpa [γ] using same
  obtain ⟨s,hs,hzero⟩ := exists_hasDerivAt_eq_zero
    (f' := fun s => r*D db f (γ s)) zero_lt_one (HasDerivAt.continuousOn der) eq
    (fun s hs => der s (Ioo_subset_Icc_self hs))
  exact (mul_eq_zero.mp hzero).resolve_right (hd _ (path s (Ioo_subset_Icc_self hs))).2.ne'

/-- The gauges in the two local charts are deduced to agree here,
not fixed once and for all along the ray. -/
theorem chart_germ_at_meeting {x : Point} (he : q.e.ℓ = q'.e.ℓ)
    (h : Smooth q x) (h' : Smooth q' x) (meet : q.Φ x = q'.Φ x)
    (field : q.u =ᶠ[𝓝 (q.graph x)] q'.u) : q.Φ =ᶠ[𝓝 x] q'.Φ := by
  let f := q.e.ℓ ∘ q.u
  have eq : q.graph x = q'.graph x := by simp only [Chart.graph,meet]
  have sm : ContDiffAt ℝ ∞ f (q.graph x) :=
    q.e.ℓ.contDiff.contDiffAt.comp _ h.physical
  have pos : 0 < D db f (q.graph x) := by
    have hD : D db f (q.graph x) = q.e.ℓ (D db q.u (q.graph x)) :=
      ((HasD.eval (h.physical.differentiableAt (by simp)) db).linear q.e.ℓ).value
    rw [hD,(cartesian_gradient h).2]
    exact inv_pos.mpr h.valid.positive
  have near : ∀ᶠ y in 𝓝 (q.graph x), DifferentiableAt ℝ f y ∧ 0 < D db f y := by
    have hD : ContinuousAt (D db f) (q.graph x) := (step_smooth sm (some 0)).continuousAt
    filter_upwards [(sm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
      hD.eventually (lt_mem_nhds pos)] with y hy hp
    exact ⟨hy.differentiableAt le_rfl,hp⟩
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp near
  have cq : Tendsto q.graph (𝓝 x) (𝓝 (q.graph x)) := h.valid.graph_smooth.continuousAt
  have cq' : Tendsto q'.graph (𝓝 x) (𝓝 (q.graph x)) :=
    eq.symm ▸ h'.valid.graph_smooth.continuousAt.tendsto
  obtain ⟨c,hc⟩ := h.valid.coordinate
  obtain ⟨d,hd⟩ := h'.valid.coordinate
  have level : ∀ᶠ y in 𝓝 x, f (q'.graph y) = label y + d := by
    filter_upwards [cq'.eventually field,hd] with y hy he'
    change q.e.ℓ (q.u (q'.graph y)) = _
    rw [hy,he]
    exact he'
  have cd : c = d := by
    have l : f (q.graph x) = label x + c := hc.self_of_nhds
    rw [eq,level.self_of_nhds] at l
    exact (add_left_cancel l).symm
  subst d
  have n := Metric.ball_mem_nhds (q.graph x) hδ
  filter_upwards [cq n,cq' n,hc,level] with y hy hy' ly ly'
  refine sub_eq_zero.mp (normal_injective (f := f) (convex_ball _ _)
    hy' hy (fun _ hw => ball hw) ?_ (ly'.trans ly.symm))
  rw [Chart.graph,Chart.graph,add_sub_add_left_eq_sub,← sub_smul,sub_sub_sub_cancel_right]

/-- Continue the equality over a closed interval of physical times.
The physical germ is needed only at meetings. -/
theorem chart_overlap_germ {p : ℝ → Point} (ht : 0 ≤ t) (hp : Continuous p)
    (he : q.e.ℓ = q'.e.ℓ) (initial : q.Φ (p 0) = q'.Φ (p 0))
    (h : ∀ s ∈ Icc 0 t, Smooth q (p s))
    (h' : ∀ s ∈ Icc 0 t, Smooth q' (p s))
    (fields : ∀ s ∈ Icc 0 t, q.graph (p s) = q'.graph (p s) →
      q.u =ᶠ[𝓝 (q.graph (p s))] q'.u) :
    q.Φ =ᶠ[𝓝 (p t)] q'.Φ := by
  let I := Icc (0:ℝ) t
  let E : Set I := {s | q.Φ (p s) = q'.Φ (p s)}
  have cont : Continuous (fun s : I => p s) := hp.comp continuous_subtype_val
  have get (s : I) (hs : s ∈ E) : q.Φ =ᶠ[𝓝 (p s)] q'.Φ := by
    change q.Φ (p s) = q'.Φ (p s) at hs
    exact chart_germ_at_meeting he (h s s.property) (h' s s.property) hs
      (fields s s.property (by simp only [Chart.graph,hs]))
  have ho : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    exact fun s hs => (get s hs).comp_tendsto cont.continuousAt.tendsto
  have cf : Continuous (fun s : I => q.Φ (p s)) := continuous_iff_continuousAt.mpr fun s =>
    (h s s.property).graph.continuousAt.comp (f := fun y : I => p y) cont.continuousAt
  have cg : Continuous (fun s : I => q'.Φ (p s)) := continuous_iff_continuousAt.mpr fun s =>
    (h' s s.property).graph.continuousAt.comp (f := fun y : I => p y) cont.continuousAt
  haveI : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  have hall : E = univ := IsClopen.eq_univ ⟨isClosed_eq cf cg,ho⟩
    ⟨⟨0,left_mem_Icc.mpr ht⟩,initial⟩
  exact get ⟨t,right_mem_Icc.mpr ht⟩ (by rw [hall]; trivial)

/-- A single label of a chart of the given development. The tilt v
is just the value of the lapse at this label. -/
def ChartRay (u : Development P) (q : Chart) (a : ℝ) (z : Strip.Point 2) (v τ : ℝ) : Prop :=
  ∀ s ∈ Ico 0 τ, let x := atLabel (a+s*v) z
    Smooth q x ∧ q.graph x ∈ u.dom ∧ q.u =ᶠ[𝓝 (q.graph x)] u.sol

theorem ChartRay.physical (h : ChartRay u q a z v τ) (hv : 0 < v)
    (ht : 0 ≤ t) (hs : t < τ*v) :
    let x := atLabel (a+t) z
    Smooth q x ∧ q.graph x ∈ u.dom ∧ q.u =ᶠ[𝓝 (q.graph x)] u.sol := by
  have hh := h (t/v) ⟨div_nonneg ht hv.le,(div_lt_iff₀ hv).mpr hs⟩
  rwa [div_mul_cancel₀ _ hv.ne'] at hh

/-- For every common physical time, the two spacings are equal. -/
theorem chart_overlap (he : q.e.ℓ = q'.e.ℓ) (initial : q.Φ (atLabel a z) = q'.Φ (atLabel a z))
    (hv : 0 < v) (hv' : 0 < v') (h : ChartRay u q a z v τ) (h' : ChartRay u q' a z v' τ')
    (ht : 0 ≤ t) (ht₁ : t < τ*v) (ht₂ : t < τ'*v') :
    q.J (atLabel (a+t) z) = q'.J (atLabel (a+t) z) := by
  let p := fun s => atLabel (a+s) z
  have hp : Continuous p :=
    ((continuous_const.add continuous_id).smul continuous_const).add continuous_const
  have eq := chart_overlap_germ (p := p) ht hp he (by simpa only [p,add_zero] using initial)
    (fun s hs => (h.physical hv hs.1 (hs.2.trans_lt ht₁)).1)
    (fun s hs => (h'.physical hv' hs.1 (hs.2.trans_lt ht₂)).1) (by
      intro s hs meet
      have left := (h.physical hv hs.1 (hs.2.trans_lt ht₁)).2.2
      have right := (h'.physical hv' hs.1 (hs.2.trans_lt ht₂)).2.2
      change q.graph (atLabel (a+s) z) = q'.graph (atLabel (a+s) z) at meet
      rw [← meet] at right
      exact left.trans right.symm)
  exact congrArg (fun L : Point →L[ℝ] ℝ => L db) (eq.fderiv_eq (𝕜 := ℝ))

/-- An equivalent form using the two possibly different tilted times. -/
theorem chart_overlap_at {s s' : ℝ}
    (he : q.e.ℓ = q'.e.ℓ) (initial : q.Φ (atLabel a z) = q'.Φ (atLabel a z))
    (hv : 0 < v) (hv' : 0 < v') (h : ChartRay u q a z v τ) (h' : ChartRay u q' a z v' τ')
    (hs : s ∈ Ico 0 τ) (hs' : s' ∈ Ico 0 τ') (same : s*v = s'*v') :
    q.J (atLabel (a+s*v) z) = q'.J (atLabel (a+s'*v') z) := by
  rw [← same]
  exact chart_overlap he initial hv hv' h h' (mul_nonneg hs.1 hv.le)
    (mul_lt_mul_of_pos_right hs.2 hv) (same.trans_lt (mul_lt_mul_of_pos_right hs'.2 hv'))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.chart_overlap
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.chart_overlap_at
