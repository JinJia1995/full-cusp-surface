import FullCuspMatches
import FullCuspEquations
import FullCuspFirst
import FullCuspShape
import FullCuspExterior
import FullCuspAnnulus

/-!
# From the mixed graph estimates to the separate physical charts

Strict convexity is only used on the shape window, which may be much
narrower than the native range of labels. To estimate the gradient
outside this window we split the complement in two. Inside the native
chart, the annulus estimate keeps the spacing bounded away from zero.
Beyond the native chart, the regular exterior comparison applies.
-/
namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

open FullAtlas

theorem margin_pos (g : Setup A D B Ω f w x₀ ℓ) :
    0 < g.ref.lower*(g.win.r/2)^2/2 := by
  have := g.win.radius
  have := g.ref.low
  positivity

namespace Cut
variable (c : Cut b J i) (m : c.graph.Graph)
  (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
  (tight : τ ≤ g.shapeTol) (small : b.ξ J i ≤ min τ 1)

include hτ hT narrow tight small in
theorem edges (y : Plane) :
    0 < c.P m 1 (c.H y) y (-g.win.r) ∧ 0 < c.P m 1 (c.H y) y g.win.r := by
  have within : baseTime w x₀ τ ≤ c.H y := by
    linarith [(c.frame_time hτ hT narrow y).1]
  have h := c.annulus m hτ hT narrow tight small y _ (right_mem_Icc.mpr within)
  have left : -g.win.r ∈ Icc (-g.ref.r) g.ref.r :=
    ⟨neg_le_neg g.win.small.le,(neg_le_self g.win.radius.le).trans g.win.small.le⟩
  have right : g.win.r ∈ Icc (-g.ref.r) g.ref.r :=
    ⟨(neg_le_neg g.win.small.le).trans (neg_le_self g.win.radius.le),g.win.small.le⟩
  have h₀ : g.win.r/2 ≤ |g.win.r| := by linarith [g.win.radius,le_abs_self g.win.r]
  exact ⟨(margin_pos g).trans_le (h _ left (by rw [abs_neg];exact h₀)),
    (margin_pos g).trans_le (h _ right h₀)⟩

def annularBound (g : Setup A D B Ω f w x₀ ℓ) (C : ℝ) : ℝ :=
  ((2:ℕ)+1 : ℕ) * (C + 2*C*C) / (g.ref.lower*(g.win.r/2)^2/2)

theorem gradient_estimate
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (tight : τ ≤ g.shapeTol) (small : b.ξ J i ≤ min τ 1)
    {L C : ℝ} (hL : 0 < L) (first : c.FirstBound m L)
    (exterior : ∀ p, time 2 (toTilt i.d p) ∈ Ioo (Plane.T w x₀ - τ) c.S →
      2*b.d < |Cartesian.longitudinal 2 p - g.ref.track (Plane.T w x₀) 0| →
      spatialGradSize c.U p ≤ C)
    (p : Space 2) (ht : time 2 p ∈ Ioo (baseTime w x₀ τ) (c.H (FullAtlas.transverse p)))
    (outside : ∀ a ∈ Ioo (-g.win.r) g.win.r,
      c.P m 0 (time 2 p) (FullAtlas.transverse p) a ≠ Cartesian.longitudinal 2 p) :
    spatialGradSize c.U p ≤ max C (annularBound g L) := by
  let t := time 2 p
  let y := FullAtlas.transverse p
  have native := c.in_native_time hτ hT narrow y t (Ioo_subset_Ico_self ht)
  have hs : δ ≤ 1/12 := by apply le_of_mul_le_mul_left _ (hτ.trans hT); linarith
  by_cases off : ∀ a ∈ Ioo (-g.ref.r) g.ref.r,
      c.P m 0 t y a ≠ Cartesian.longitudinal 2 p
  · refine le_trans (exterior p ?_ ?_) (le_max_left _ _)
    · rw [time_tilt (c.physical.forward _).ne']
      exact native
    · refine far_of_no_label c.graph native (by linarith [g.ref.width]) ?_ ?_ off
      · exact ((c.pcontinuous m hs 0 (by decide)).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
      · intro a ha
        exact c.position_error m hτ hT narrow y t (Ioo_subset_Icc_self ht) a
          ⟨by linarith [ha.1,g.ref.width],by linarith [ha.2,g.ref.width]⟩
  push_neg at off
  obtain ⟨a,ha,eq⟩ := off
  have out : g.win.r/2 ≤ |a| := by
    by_contra! bad
    exact outside a (abs_lt.mp (bad.trans (half_lt_self g.win.radius))) eq
  have low := c.annulus m hτ hT narrow tight small y t (Ioo_subset_Icc_self ht) a
    (Ioo_subset_Icc_self ha) out
  have reg := c.regular y t
    ⟨show 0 < time 2 p from (by unfold baseTime at ht; linarith [ht.1]),ht.2⟩
    (c.P m 0 t y a)
  have local_eq : ∀ᶠ z in 𝓝 y, ∀ᶠ v in 𝓝 a,
      c.U (event t (c.P m 0 t z v) z) = c.Q m 0 t z v := by
    have h : t < c.H y := ht.2
    filter_upwards [(isOpen_lt continuous_const c.top).mem_nhds h] with z hz
    exact Eventually.of_forall (c.actual m z t (c.in_native_time hτ hT narrow z t ⟨ht.1.le,hz⟩))
  have bound := gradient_at_label (P := c.P m 0 t) (Q := c.Q m 0 t)
    (margin_pos g) hL low reg local_eq
    (c.pjet m 0 (by decide) y t a ha) (c.qjet m 0 (by decide) y t a ha)
    (first y t ht a ha)
  rw [eq] at bound
  unfold y t at bound
  rw [event_coordinates] at bound
  exact bound.trans (le_max_right _ _)

end Cut



set_option maxHeartbeats 1200000 in
theorem FrameData.bridge_uniform [FiniteDimensional ℝ E] (b : FrameData g N center radius τ)
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (tight : τ ≤ g.shapeTol) : ∃ C : ℝ, 0 < C ∧
    ∀ {δ : ℝ} {J : Init E}, 160*Plane.T w x₀ *δ ≤ τ →
    (∀ i : Parameter δ, b.ξ J i ≤ min τ 1) →
    ∀ (c : ∀ i : Parameter δ, Cut b J i) (m : ∀ i, (c i).graph.Graph),
    ∃ G : Separate (Parameter δ) 2 E, Matches b c m G ∧ G.C = C := by
  obtain ⟨L,hL,lateral⟩ := b.first_bound hτ hT
  obtain ⟨X,hX,ext⟩ := b.exterior sys prof hT
  obtain ⟨Z,hZ,lip⟩ := b.time_estimate hτ hT
  let D₀ := 2*Plane.T w x₀ * 8
  let C := max D₀ (max Z (max L (max X (Cut.annularBound g L))))
  have dc : D₀ ≤ C := le_max_left _ _
  have zc : Z ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have lc : L ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have xc : max X (Cut.annularBound g L) ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hL.trans_le lc,?_⟩
  intro δ J narrow small c m
  have first (i) := lateral (c i) (m i) narrow
  have hs : δ ≤ 1/12 := by apply le_of_mul_le_mul_left _ (hτ.trans hT);linarith
  have zd : 2*Plane.T w x₀ * (8*δ) ≤ C :=
    (mul_le_mul_of_nonneg_left (show 8*δ ≤ 8 from by linarith) (by linarith : 0 ≤ 2*Plane.T w x₀)).trans dc
  have sub : Ioo (-g.win.r) g.win.r ⊆ Ioo (-g.ref.r) g.ref.r :=
    Ioo_subset_Ioo (neg_le_neg g.win.small.le) g.win.small.le
  have begin : 0 < baseTime w x₀ τ := by unfold baseTime; linarith
  refine ⟨{
    R := g.win.r
    b := baseTime w x₀ τ
    d := τ/8
    C := C
    rad := g.win.radius
    start := begin
    depth := by positivity
    bound := hL.trans_le lc
    H := fun i => (c i).H
    U := fun i => (c i).U
    P := fun i => (c i).P (m i)
    Q := fun i => (c i).Q (m i)
    ℓ := ℓ
    ref := f x₀
    high := fun i y => ((c i).frame_time hτ hT narrow y).1
    slope := fun i y z => ((c i).lip hT y z).trans (mul_le_mul_of_nonneg_right zd dist_nonneg)
    cP := fun i => (c i).pcontinuous (m i) hs
    cQ := fun i => (c i).qcontinuous (m i) hs
    lipP := fun i j hj y a _ t ht s hs =>
      (lip (c i) (m i) narrow j hj y a t ht s hs).1.trans
        (mul_le_mul_of_nonneg_right zc dist_nonneg)
    lipQ := fun i j hj y a _ t ht s hs =>
      (lip (c i) (m i) narrow j (hj.trans (by decide)) y a t ht s hs).2.trans
        (mul_le_mul_of_nonneg_right zc dist_nonneg)
    pjet := fun i j hj y t _ a ha => (c i).pjet (m i) j hj y t a (sub ha)
    qjet := fun i j hj y t _ a ha => (c i).qjet (m i) j hj y t a (sub ha)
    amplitude := fun i y t ht a ha =>
      (c i).amplitude (m i) y t (((c i).frame_time hτ hT narrow y).2 t ht) a
        (Ioo_subset_Icc_self (sub ha))
    positive := fun i y t ht a _ =>
      (c i).positive (m i) y t ((c i).in_native_time hτ hT narrow y t ht) a
    edges := fun i => (c i).edges (m i) hτ hT narrow tight (small i)
    curvature := ?_
    actual := fun i y t ht a _ =>
      (c i).actual (m i) y t ((c i).in_native_time hτ hT narrow y t ht) a
    regular := fun i y t ht _ _ => (c i).regular y t ⟨begin.trans ht.1,ht.2⟩ _
    first := ?_
    exterior := fun i p ht outside =>
      ((c i).gradient_estimate (m i) hτ hT narrow tight (small i) hL (first i)
        (ext (c i)) p ht outside).trans xc
    },⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  · intro i y a ha
    have high := ((c i).frame_time hτ hT narrow y).1
    exact (half_pos g.win.lower).trans_le ((c i).curvature (m i) hτ hT narrow tight y _
      (right_mem_Icc.mpr (by linarith)) a (Ioo_subset_Icc_self ha)).1
  · intro i y t ht a ha
    obtain ⟨p,q,v⟩ := first i y t ht a (sub ha)
    refine ⟨p.trans lc,q.trans lc,?_⟩
    intro k
    obtain ⟨K,Z,hK,hZ,dp,dq⟩ := v k
    exact ⟨K,Z,hK.trans lc,hZ.trans lc,dp,dq⟩


theorem FrameData.bridge [FiniteDimensional ℝ E] (b : FrameData g N center radius τ)
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (tight : τ ≤ g.shapeTol)
    (small : ∀ i : Parameter δ, b.ξ J i ≤ min τ 1)
    (c : ∀ i : Parameter δ, Cut b J i) (m : ∀ i, (c i).graph.Graph) :
    ∃ G : Separate (Parameter δ) 2 E, Matches b c m G := by
  obtain ⟨_,_,h⟩ := b.bridge_uniform sys prof hτ hT tight
  obtain ⟨G,valid,_⟩ := h narrow small c m
  exact ⟨G,valid⟩

end
end Cusp.FullClock

#print axioms Cusp.FullClock.Cut.gradient_estimate
#print axioms Cusp.FullClock.FrameData.bridge_uniform
#print axioms Cusp.FullClock.FrameData.bridge
