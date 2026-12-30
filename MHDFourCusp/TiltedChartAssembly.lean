import MHDFourCusp.TiltedChartEnvelope
import MHDFourCusp.TiltedChartWellBudget
import MHDFourCusp.TiltedChartOpenRate
import MHDFourCusp.TiltedChartOpenSmooth

/-!
# Uniform physical tests for a graph of cusp times

The two numerical prices are chosen before the amplitude. Only the flat
chart supplies an entrance oscillation test. The angular test on the other
charts concerns derivatives of an ordinary scalar spacing, not of its
minimum or its minimizing label.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology
open FullBoundary (Problem Development)
open FullCover (Angles Slope)
open PressureRows (Chart)
open History (speed angleFrom liftAngle wellCost wellThreshold well_threshold)

structure Prices where
  c : ℝ
  k : ℝ
  K : ℝ
  D : ℝ
  J₀ : ℝ
  B : ℝ
  floor : 0 < c
  bend : 0 < k
  high : 0 < K
  angular : 0 ≤ D

def Prices.threshold (w : Prices) (i : Family) :=
  max (flatThreshold i w.c w.J₀ w.B) (wellThreshold i w.c w.k w.K w.D)

/-- Test the original spacing on late *regular* slices. There is no
ambient extension at the singular top, not even a scalar one. -/
def AngularData (w : Prices) (q : Chart) (t₀ T ε κ r : ℝ) (z : Angles) (p : Slope) : Prop :=
  (∀ j : PressureRows.Axis, Function.Periodic q.Φ ((2*Real.pi) • PressureRows.dy j)) ∧
  ∀ᶠ s in 𝓝[<] T, ∀ x, FullLeaves.Well.inWell x →
    History.FiberBounds (liftedSpacing q t₀) (FullLeaves.Well.H κ s p x) (liftAngle z x)
      r w.k w.K (w.D*ε^52)

open Cusp.FullLeaves in
theorem Sheet.open_test {w : Prices} {i : Family} {P : Problem 2 State} {u : Development P}
    {a b : Strip.Point 2} {q₀ : Chart} {t₀ ε κ r : ℝ} {z : Angles} {p : Slope}
    (h : Sheet u q₀ t₀ i ε (fun y : Icc a b => speed κ p (offset z y)))
    (he : 0 < ε) (hk : 0 < κ) (hκ : κ ≤ 1/12) (hp : ‖p‖ ≤ κ)
    (hr : 0 < r) (left : a 0 = -r) (right : b 0 = r)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (hK : 584*(w.D*ε^52) ≤ w.K)
    (data : AngularData w h.q t₀ h.T ε κ r z p) :
    h.history.WellTest (offset z) κ (clockFactor i*ε/2)
      (wellCost ((51/49)*ε^50) κ w.k w.K (w.D*ε^52)) p := by
  let f := liftedSpacing h.q t₀
  have same (y : Icc a b) (hc : ∀ j, 0 < Real.cos (angleFrom z y j)) (s : ℝ) :
      f (s * speed κ p (angleFrom z y),liftAngle z (Well.coords (angleFrom z y)),y.val 0) =
        h.q.J (h.F (atLabel s y)) := by
    have eq : liftAngle z (Well.coords (angleFrom z y)) =
        fun j : Fin 2 => z j + Real.arcsin (Real.sin (y.val j.succ-z j)) := by
      funext j
      fin_cases j <;> rfl
    rw [h.clock,eq]
    exact liftedSpacing_eq h.q t₀ data.1 z y hc _
  right
  change ∀ᶠ s in 𝓝[<] h.T, _
  filter_upwards [Ioo_mem_nhdsLT h.pos,data.2,h.dynamics.late_rate he h.pos] with s hs bounds late
  have jets (x) (hx : Well.inWell x) :
      History.PhysicalFiber f (Well.H κ s p x) (liftAngle z x) r w.k w.K (w.D*ε^52) :=
    ⟨bounds x hx,fun _ hl => h.lift_smooth data.1 lo up ⟨hs.1.le,hs.2⟩ hx (by rwa [left,right])⟩
  have nn (y : Icc a b) : 0 ≤ h.history.J s y := by
    have step := (h.last.cone s ⟨hs.1.le,hs.2⟩ y).1
    have pos := mul_pos (mul_pos (clockFactor_pos i) he) (sub_pos.mpr hs.2)
    exact (h.last.nonneg y).trans (sub_nonneg.mp (pos.le.trans step))
  have hδ := mul_nonneg w.angular (pow_nonneg he.le 52)
  have bud : wellCost s κ w.k w.K (w.D*ε^52) ≤ wellCost ((51/49)*ε^50) κ w.k w.K (w.D*ε^52) := by
    apply le_trans _ (h.history.wellCost_horizon hk w.bend hδ hK)
    change _ ≤ wellCost h.T κ w.k w.K (w.D*ε^52)
    have ht := h.pos
    have h₀ := hs.1
    have hs' := hs.2.le
    have hw := w.bend
    have h₁ := w.high
    unfold wellCost FullSchur.loss
    gcongr
  apply History.slice_of_physical (y₀ := z) (f := f) hs.1 nn hk hp hr w.bend hδ hK
    left right lo up bud (fun y hc _ => same y hc s) jets
  intro x hx l hl
  obtain ⟨y,hy,eq,hc⟩ := History.angle_label lo up z hx (a := l)
    (by rw [left,right]; exact Ioo_subset_Icc_self hl)
  have diff := (jets _ hx).smooth l (Ioo_subset_Icc_self hl)
  rw [← eq,History.well_time hc,← hy] at diff ⊢
  exact physical_late_rate he ((by norm_num : (0:ℝ) < 1/2).trans_le
    (FullCover.torus_rate hk hκ hp _).1) (torus_rate_upper hk hκ hp _)
    (diff.differentiableAt (by norm_num)) (Eventually.of_forall (same y hc)) (late y)

/-- One common threshold for all developments, all longitudinal widths
and the whole closed slope disk. -/
theorem Prices.graph (w : Prices) (i : Family) {d : ℝ} (hd : w.threshold i ≤ d) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
    {t₀ r : ℝ} {a b : Strip.Point 2},
    0 < r → a 0 = -r → b 0 = r →
    (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
    ∀ (flat : Sheet u q₀ t₀ i ε (fun _ : Icc a b => 1)) (H : Pencil u q₀ t₀ i ε (ε*d) a b),
    flat.B = w.B →
    (∀ y, w.c*ε^51 ≤ flat.history.J 0 y) →
    (∀ y z : Icc a b, y.val 0 = z.val 0 →
      |flat.history.J 0 y - flat.history.J 0 z| ≤ w.J₀*ε^52) →
    (∀ y : Icc a b, |(jet [none] (state flat.q ∘ flat.F) (atLabel 0 y)).2.1.1 +
      ε*i.k| ≤ w.J₀*ε^2) →
    (∀ z p hp, let h := H z p hp
      AngularData w h.q t₀ h.T ε (ε*d) r z p) →
    ∃ hi T X, hi ≤ 2*ε^50 ∧ ContactGraph u q₀ t₀ (ε*d) flat.T hi T X := by
  obtain ⟨hf,hw⟩ := max_le_iff.mp hd
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    well_threshold.{0} i w.floor w.bend w.high w.angular hw] with ε he data
  obtain ⟨_,hκ,hκ',hK,budget⟩ := data
  intro P u q₀ t₀ r a b hr left right lo up flat H hB floor osc entry angular
  have dyn : Dynamics u flat.q flat.F flat.T flat.G i ε w.B := hB ▸ flat.dynamics
  obtain ⟨hi,ord,narrow,thin⟩ := flat_small_at w.floor hf ⟨he.1,he.2.le⟩ flat.history
    dyn (fun _ => rfl) floor osc entry
  have small := budget flat.history floor
  obtain ⟨T,X,h⟩ := envelope he.1 hκ hκ' lo up flat H ord narrow thin
    (half_pos (mul_pos (clockFactor_pos i) he.1)) small (by
      intro z p hp
      exact (H z p hp).open_test he.1 hκ hκ' hp hr left right lo up hK (angular z p hp))
  refine ⟨hi,T,X,?_,h⟩
  have ht : flat.T ≤ (51/49)*ε^50 := by simpa only [sub_zero] using flat.last.duration
  change hi < flat.T*(1+ε*d/20) at narrow
  linarith only [narrow,ht,mul_le_mul_of_nonneg_left hκ' flat.pos.le,flat.pos]

/-- The prescribed order is strict even when the two points on the
different tori have unrelated transverse coordinates. -/
theorem entrance_order (A : Family → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j : Family, i.index < j.index →
    ∀ s t u v : ℝ, |s-i.τ/ε| ≤ A i → |t-j.τ/ε| ≤ A j →
    0 < u → v ≤ 2*ε^50 → t+v < s+u := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases lt : i.index < j.index
  · have h : ∀ᶠ ε : ℝ in 𝓝 0, ε*(A i+A j+2*ε^50) < i.τ-j.τ :=
      (show ContinuousAt (fun x : ℝ => x*(A i+A j+2*x^50)) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using sub_pos.mpr (Family.τ_anti lt))
    filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with ε he gap
    intro _ s t u v hs ht hu hv
    have hd : A i+A j+2*ε^50 < (i.τ-j.τ)/ε :=
      (lt_div_iff₀ (show 0 < ε from he)).mpr (by rw [mul_comm]; exact gap)
    rw [sub_div] at hd
    linarith only [hd,(abs_le.mp hs).1,(abs_le.mp ht).2,hu,hv]
  · exact Eventually.of_forall fun _ hij => (lt hij).elim

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
