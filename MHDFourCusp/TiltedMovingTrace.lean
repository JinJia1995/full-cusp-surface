import MHDFourCusp.TiltedChartSheet
import MHDFourCusp.ClockVariationTube
import MHDFourCusp.EntranceSlice

/-!
# The left trace at fixed Cartesian position on both sides of contact

The inverse of the limiting pressure graph represents the actual values
of the development as Cartesian time approaches the contact time with x
held fixed. The proof also works at the cusp itself. It uses bracketing
on open sheets, without evaluating the solution at the terminal point.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart db)
open Divergence (dt)

variable {a b : Strip.Point 2} {P : Problem 2 State} {u : Development P}
  {q q₀ : Chart} {t₀ ε T : ℝ} {i : Family} {g : Icc a b → ℝ}
  {F : Point → Point} {G X A : Icc a b → ℝ} {R : Icc a b → State} {Z : Icc a b → Q}

private theorem line_angle (y : Icc a b) (x : ℝ) (j : Fin 2) :
    (line y x).val j.succ = y.val j.succ := by
  by_cases h : x ∈ span y
  · rw [line_eq h]
    simp [Pi.single_apply]
  simp [line,h]

private theorem graph_event (t : ℝ) (z : Strip.Point 2) :
    q.graph (atLabel t z) = FullAtlas.event t (q.Φ (atLabel t z)) (fun j => z j.succ) := by
  have h : atLabel t z = FullAtlas.event t (z 0) (fun j => z j.succ) :=
    Terminal.ClockVariation.space_event t z
  rw [h,Terminal.event_graph]
  rfl

private theorem physical_delay (t₀ T : ℝ) :
    Tendsto (fun t => t-t₀) (𝓝[<] (t₀+T)) (𝓝[<] T) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (show Tendsto (fun t => t) (𝓝[<] (t₀+T)) (𝓝 (t₀+T)) from
      nhdsWithin_le_nhds).sub_const t₀
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change t < t₀+T at ht
    change t-t₀ < T
    linarith only [ht]

/-- Transfer a limiting label value to a vertical Cartesian ray.
The interval of strict monotonicity is used only on the limiting face. -/
theorem DomainTrace.vertical (trace : DomainTrace u q F T G X Z R A)
    (hT : 0 < T) (sm : ∀ s ∈ Ico 0 T, ∀ z : Icc a b, Smooth q (F (atLabel s z)))
    {y : Icc a b}
    (clock : ∀ s, ∀ z : Icc a b, (∀ j : Fin 2, z.val j.succ = y.val j.succ) →
      F (atLabel s z) = atLabel (t₀+s) z)
    {V : Set ℝ} (sub : V ⊆ span y) (strict : StrictMonoOn (X ∘ line y) V)
    {x : ℝ} (hx : V ∈ 𝓝 x) :
    let point := fun t => FullAtlas.event t (X (line y x)) (fun j => y.val j.succ)
    (∀ᶠ t in 𝓝[<] (t₀+T), point t ∈ u.dom) ∧
      Tendsto (fun t => u.sol (point t)) (𝓝[<] (t₀+T)) (𝓝 (Z (line y x)).1) := by
  intro point
  let φ := fun s z => q.Φ (F (atLabel s (line y z)))
  have stamp (s z : ℝ) : F (atLabel s (line y z)) = atLabel (t₀+s) (line y z) :=
    clock s _ (line_angle y z)
  have cont (s : ℝ) (hs : s ∈ Ico 0 T) : ContinuousOn (φ s) V := by
    have position : Continuous (fun l : Icc a b => atLabel (t₀+s) l) :=
      continuous_const.add ((Cartesian.spatial 2).continuous.comp continuous_subtype_val)
    have line' := position.comp_continuousOn ((line_cont y).mono sub)
    intro z hz
    have h := (sm s hs (line y z)).graph.continuousAt
    rw [stamp] at h
    simp only [φ,stamp]
    exact h.comp_continuousWithinAt (f := fun z => atLabel (t₀+s) (line y z)) (line' z hz)
  have cy : ContinuousAt (fun z => (Z (line y z)).1) x :=
    (trace.continuous.2.1.fst.comp_continuousOn ((line_cont y).mono sub)).continuousAt hx
  have anchor (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ s in 𝓝[<] T, point (t₀+s) ∈ u.dom ∧
        dist (u.sol (point (t₀+s))) (Z (line y x)).1 < δ := by
    have near := cy.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hδ))
    obtain ⟨r,hr,both⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hx near)
    rw [Real.closedBall_eq_Icc] at both
    have inside : Icc (x-r) (x+r) ⊆ V := fun _ hz => (both hz).1
    have lt := sub_lt_self x hr
    have gt := lt_add_of_pos_right x hr
    have short := lt.le.trans gt.le
    have hmem := mem_of_mem_nhds hx
    have left : X (line y (x-r)) < X (line y x) :=
      strict (inside (left_mem_Icc.mpr short)) hmem lt
    have right : X (line y x) < X (line y (x+r)) :=
      strict hmem (inside (right_mem_Icc.mpr short)) gt
    have lo := (trace.position.tendsto_at (line y (x-r))).eventually (gt_mem_nhds left)
    have hi := (trace.position.tendsto_at (line y (x+r))).eventually (lt_mem_nhds right)
    filter_upwards [Ico_mem_nhdsLT hT,lo,hi,
      Metric.tendstoUniformly_iff.mp trace.packed _ (half_pos hδ)] with s hs low high err
    obtain ⟨z,hz,eq⟩ := intermediate_value_Icc short ((cont s hs).mono inside)
      (show X (line y x) ∈ Icc (φ s (x-r)) (φ s (x+r)) from ⟨low.le,high.le⟩)
    have on_chart : physicalRay q F (line y z) s = point (t₀+s) := by
      unfold φ at eq
      rw [stamp] at eq
      rw [physicalRay,stamp,graph_event,eq]
      simp only [point,line_angle]
    rw [← on_chart]
    have h := trace.inside s hs (line y z)
    refine ⟨h.1,?_⟩
    rw [h.2.2.1]
    have mid : dist (q.U (F (atLabel s (line y z)))) (Z (line y z)).1 < δ/2 := by
      have bound := err (line y z)
      rw [Prod.dist_eq] at bound
      rw [dist_comm]
      exact (le_max_left _ _).trans_lt bound
    have close : dist (Z (line y z)).1 (Z (line y x)).1 < δ/2 := (both hz).2
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add mid close).trans_eq (add_halves δ))
  have lift (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ t in 𝓝[<] (t₀+T), point t ∈ u.dom ∧ dist (u.sol (point t)) (Z (line y x)).1 < δ := by
    filter_upwards [(physical_delay t₀ T).eventually (anchor δ hδ)] with t h
    have eq : t₀+(t-t₀)=t := by ring
    simpa only [eq] using h
  exact ⟨(lift 1 zero_lt_one).mono fun _ h => h.1,
    Metric.tendsto_nhds.mpr fun δ hδ => (lift δ hδ).mono fun _ h => h.2⟩


/-- A single function on an interval of Cartesian x describes the left trace
of the development and the signed inverse cubic expansion, including the
central value. No continuation on or above the last graph is needed. -/
theorem DomainTrace.fixed_trace (trace : DomainTrace u q F T G X Z R A)
    (hT : 0 < T) (sm : ∀ s ∈ Ico 0 T, ∀ z : Icc a b, Smooth q (F (atLabel s z)))
    {y : Icc a b} (zero : G y = 0)
    (clock : ∀ s, ∀ z : Icc a b, (∀ j : Fin 2, z.val j.succ = y.val j.succ) →
      F (atLabel s z) = atLabel (t₀+s) z) :
    ∃ (V : Set ℝ) (U : ℝ → State) (K : ℝ), 0 < K ∧ V ∈ 𝓝 (0:ℝ) ∧
      V ⊆ span y ∧ StrictMonoOn (X ∘ line y) V ∧ (∀ r ∈ V, U (X (line y r)) = (Z (line y r)).1) ∧
      U (X y) = (Z y).1 ∧
      (∀ᶠ x in 𝓝 (X y), let point := fun t => FullAtlas.event t x (fun j => y.val j.succ)
        (∀ᶠ t in 𝓝[<] (t₀+T), point t ∈ u.dom) ∧
          Tendsto (fun t => u.sol (point t)) (𝓝[<] (t₀+T)) (𝓝 (U x))) ∧
      ∀ᶠ x in 𝓝[≠] (X y), CubeTrace.Expansion V (X ∘ line y) U 0 (A y / 6) K (Z y).1 (R y) x := by
  obtain ⟨⟨_,_,_,V,hV,sub,strict,U,hU,K,hK,exp⟩,_⟩ := trace.contact y zero
  refine ⟨V,U,K,hK,hV,sub,strict,hU,by simpa using hU 0 (mem_of_mem_nhds hV),?_,exp⟩
  have cont : ContinuousOn (X ∘ line y) V :=
    (trace.continuous.1.comp_continuousOn (line_cont y)).mono sub
  have inner : ∀ᶠ r in 𝓝 (0:ℝ), V ∈ 𝓝 r := eventually_eventually_nhds.mpr hV
  have labels := CubeTrace.labels hV cont strict inner
  simp only [Function.comp_apply,line_zero] at labels
  filter_upwards [labels] with x hx
  obtain ⟨r,hr,eq,hrr,_⟩ := hx
  subst x
  rw [hU r hr]
  exact trace.vertical hT sm clock sub strict hrr

open FullCover (Angles Slope qCos rate)
open History (speed)

theorem center_speed {κ : ℝ} {p : Slope} {y₀ : Angles} {y : Icc a b}
    (per : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset y₀ y j)
    (z : Icc a b) (hz : ∀ j : Fin 2, z.val j.succ = y.val j.succ) :
    speed κ p (offset y₀ z) = 1 := by
  have equal : offset y₀ z = offset y₀ y := funext fun j => by simp [offset,hz j]
  rw [equal]
  have cos (j) : Real.cos (offset y₀ y j) = 1 := (Real.cos_eq_one_iff _).mpr (per j)
  have sin (j) : Real.sin (offset y₀ y j) = 0 := by
    nlinarith only [Real.sin_sq_add_cos_sq (offset y₀ y j),cos j]
  simp [speed,rate,qCos,FullCover.dot,cos,sin]

/-- On an actual supporting tilted sheet the same pole, state and
signed coefficient occur in the limit at fixed physical x. -/
theorem Sheet.fixed_trace {κ : ℝ} {p : Slope} {y₀ : Angles}
    (h : Sheet u q₀ t₀ i ε (fun z : Icc a b => speed κ p (offset y₀ z))) {y : Icc a b}
    (zero : h.G y = 0) (per : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset y₀ y j) :
    ∃ (X : Icc a b → ℝ) (Z : Icc a b → Q) (R : Icc a b → State) (A : Icc a b → ℝ)
      (v : Q) (U : ℝ → State) (K : ℝ), DomainTrace u h.q h.F h.T h.G X Z R A ∧
      limitPoint h.F h.T X y ∈ frontier u.dom ∧ limitPoint h.F h.T X y ∉ u.dom ∧
      Tendsto (fun s => (h.T - s) • jacobian u h.q h.F y s)
        (𝓝[<] h.T) (𝓝 (Sobolev.poleMatrix h.q (Z y) v)) ∧
      Module.finrank ℝ (LinearMap.range (Sobolev.poleMatrix h.q (Z y) v).toLinearMap) = 1 ∧
      0 < A y ∧ R y = q₀.e.vector ((Z y).1,(Z y).2.1.2) ∧ q₀.e.ℓ (R y) = 1 ∧
      0 < K ∧ U (X y) = (Z y).1 ∧
      (∀ᶠ x in 𝓝 (X y), let point := fun t => FullAtlas.event t x (fun j => y.val j.succ)
        (∀ᶠ t in 𝓝[<] (t₀+h.T), point t ∈ u.dom) ∧
          Tendsto (fun t => u.sol (point t)) (𝓝[<] (t₀+h.T)) (𝓝 (U x))) ∧
      ∀ᶠ x in 𝓝[≠] (X y),
        ‖U x - (Z y).1 - CubeTrace.signedRealCubeRoot ((x-X y)/(A y/6)) • R y‖ ≤
          K*|x-X y|^(2/3:ℝ) := by
  obtain ⟨X,Z,R,A,v,d,_,diff,_,sm⟩ := h.dynamics
  obtain ⟨cubic,vec,_,_,fr,out⟩ := d.contact y zero
  have clock (s) (z : Icc a b) (hz : ∀ j : Fin 2, z.val j.succ = y.val j.succ) :
      h.F (atLabel s z) = atLabel (t₀+s) z := by
    rw [h.clock,center_speed per z hz,mul_one]
  obtain ⟨_,U,K,hK,_,_,_,_,mid,states,exp⟩ := d.fixed_trace h.pos sm zero clock
  have pole := diff.pole y zero
  refine ⟨X,Z,R,A,v y,U,K,d,fr,out,pole.1,pole.2.2,cubic.1,by rwa [← h.row],
    by rw [← h.row]; exact cubic.2.1,hK,mid,states,?_⟩
  filter_upwards [exp] with x hx using by simpa only [Function.comp_apply,line_zero] using hx.2

#print axioms DomainTrace.vertical
#print axioms DomainTrace.fixed_trace
#print axioms Sheet.fixed_trace
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
