import MHDFourCusp.ChartState
import MHDFourCusp.PhysicalTraceLaw

/-!
# Uniform bounds on the pressure derivatives including the top face

The time derivative at fixed initial label is a sum of weak waves.
It is of order ε³. The first label derivative is of order ε. We
retain this distinction when taking any of the indicated derivatives.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized PlaneRays Regional Set Filter Topology
open scoped ContDiff

variable {i : Family} {U : Field} {l t b : ℝ} {q : Point}
  {ε η D r B : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ} {K : Set State}

def component (U : Field) (i : Family) : Scalar := fun z => pulled U (X U i) z p

structure PressureJets (i : Family) (U : Field) (l t b : ℝ) where
  F : ℕ → ℕ → Scalar
  trace : Mixed.SmoothTrace l t (b-1/2) (b+1/2) (component U i) F

theorem half_sub : past l t b ⊆ region l t b 1 :=
  fun _ hq => ⟨Ioo_subset_Ico_self hq.1,
    interval_mono (by norm_num : (1:ℝ)/2 ≤ 1) (Ioo_subset_Icc_self hq.2)⟩

theorem Band.local_p (h : Band i U K l t b 1) (hq : q ∈ past l t b) :
    Mixed.Local (component U i) q := by
  have hm : past l t b ∈ 𝓝 q := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq
  refine eventually_of_mem hm fun z hz => ?_
  have hg := h.smooth z (half_sub hz)
  have hx := (h.chart z (half_sub hz)).here
  exact (coord p).contDiff.contDiffAt.comp z
    (hg.self_of_nhds.comp z (contDiffAt_fst.prodMk hx))

theorem Band.pressure_jets (h : Band i U K l t b 1) (he : Edges i U l t b 1) :
    Nonempty (PressureJets i U l t b) := by
  obtain ⟨F,hF⟩ := Mixed.exists_smooth_trace (f := component U i)
    (a := b-1/2) (b := b+1/2) h.start (fun _ hq => (h.local_p hq).here)
      (fun k m => by
        obtain ⟨B,hB⟩ := h.state_jet he (by norm_num : (1:ℝ)/2 < 1) p k m
        exact ⟨B,fun _ hq => hB _ ⟨Ioo_subset_Ico_self hq.1,Ioo_subset_Icc_self hq.2⟩⟩)
  exact ⟨F,hF⟩

theorem closed_bound {f : Scalar} (hf : ContinuousOn f (closed l t b))
    (he : ∀ q ∈ past l t b, |f q| ≤ B) (hq : q ∈ closed l t b) : |f q| ≤ B := by
  have h := on_closed (f := fun z => min |f z| B) (g := fun z => |f z|)
    (hf.abs.inf continuousOn_const) hf.abs (fun _ hz => min_eq_left (he _ hz)) hq
  exact min_eq_left_iff.mp h

namespace PressureJets
variable (P : PressureJets i U l t b)

theorem state (ch : Chart i U l t b) : EqOn (P.F 0 0) (fun q => ch.state q p) (closed l t b) := by
  refine on_closed (P.trace.continuous 0 0).continuousOn
    ((coord p).continuous.comp_continuousOn ch.value.smooth.continuousOn) ?_
  intro z hz
  exact (P.trace.eq 0 0 hz).trans (congrArg (coord p) (ch.value.eq hz)).symm

theorem derivative (ch : Chart i U l t b) (hq : q ∈ closed l t b) :
    HasDerivAt (fun y => ch.state (q.1,y) p) (P.F 1 0 q) q.2 := by
  refine (P.trace.label_derivative hq.1 hq.2 0 0).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hq.2] with y hy
  exact (P.state ch (show (q.1,y) ∈ closed l t b from ⟨hq.1,hy⟩)).symm

theorem value_at_contact (ch : Chart i U l t b) (hd : MapsTo ch.state (closed l t b) oblique)
    {z : ℝ} (hc : Contact i U l t b z ch) :
    P.F 1 0 (t,b) = ch.main (t,b) * (gamma * ch.state (t,b) p) := by
  have hv := ch.terminal_label hd hc
  have hh := (coord p).hasFDerivAt.comp_hasDerivAt b hv
  exact (P.derivative ch (show (t,b) ∈ closed l t b from
    ⟨right_mem_Ioc.mpr ch.start,middle b⟩)).unique hh

end PressureJets

/-- Estimates required on the open rectangle, with one constant
chosen independently of the upper graph. -/
theorem bounds_on_past (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (hq : q ∈ past ((timingData i).time ε-η) (τ i) (a i)) :
    Mixed.Bounds i U (X U i) q 6 3 B ε := by
  have e := c.estimate _ _ h.formation.regular (fun y => (h.tops.horizon_bound y).le)
  have k := h.attained_in (half_sub hq)
  have he := (e.late _ k.below ((h.formation.late i).trans hq.1.1.le)).strip i
  unfold Bootstrap.q at he
  rw [k.inverse] at he
  exact he (h.in_principal (half_sub hq).2)

theorem pressure_bounds (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (P : PressureJets i U ((timingData i).time ε-η) (τ i) (a i))
    (hq : q ∈ closed ((timingData i).time ε-η) (τ i) (a i))
    (k m : ℕ) (hm : k+m ≤ 6) :
    |P.F (k+1) m q| ≤ B*ε ∧ |P.F k (m+1) q| ≤ B*ε^3 := by
  constructor
  · refine closed_bound (P.trace.continuous (k+1) m).continuousOn ?_ hq
    intro z hz
    rw [P.trace.eq (k+1) m hz,Mixed.part,Mixed.label_succ]
    exact bounds_on_past h c hz (.stateLabel p) k m hm
  · refine closed_bound (P.trace.continuous k (m+1)).continuousOn ?_ hq
    intro z hz
    obtain ⟨_,hK⟩ := h.band i
    rw [P.trace.eq k (m+1) hz,Mixed.part_succ (hK.local_p hz)]
    exact bounds_on_past h c hz (.stateTime p) k m hm

theorem pressure_close (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i)) :
    ‖ch.state (τ i,a i) - rest‖ ≤ B*ε := by
  have hv := ch.value.limit ch.start (middle (a i))
  have e := c.estimate _ _ h.formation.regular (fun y => (h.tops.horizon_bound y).le)
  apply le_of_tendsto ((hv.sub_const rest).norm)
  filter_upwards [Ioo_mem_nhdsLT ch.start] with s hs
  have hq : (s,a i) ∈ past ((timingData i).time ε-η) (τ i) (a i) := ⟨hs,middle _⟩
  exact e.state _ (h.attained_in (half_sub hq)).below

theorem main_estimate (h : Ready ε η D r C T U τ a x)
    (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i)) :
    |ch.main (τ i,a i) - ε * Pressure.slope i| ≤ C i * ε^2 := by
  obtain ⟨J,Y,v,G,A,u,w,_,_,hc,_,_,hi⟩ := (h.formation.hit i).trace
  have he := tendsto_nhds_unique (ch.strong.limit ch.start (middle (a i))) hi.main
  have e : (timingData i).P (timingData i).a₀ / genuine i rest = Pressure.slope i := by
    rw [timingData_P,mul_div_cancel_left₀ _ (genuine_ne i initial_test.domain)]
    rfl
  rw [he,←e]
  exact hc.amplitude

end MHDFourCusp.Terminal
end
