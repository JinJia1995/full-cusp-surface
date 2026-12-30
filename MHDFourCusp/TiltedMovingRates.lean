import MHDFourCusp.TiltedMovingCommon
import MHDFourCusp.TiltedMovingImplicit
import MHDFourCusp.TiltedChartBend
import MHDFourCusp.TiltedChartLiftBend

/-!
# The terminal time derivative and normal curvature on the common graph

Project the derivative of the measured packed field on the same
regular history as the graph. At the chosen angle the clock has
rate exactly one. The normal curvature is then identified by
differentiating the terminal spacing on the original open fiber.
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles Slope)
open History (speed)
open PressureRows (Chart)
open Roof (Base below slab inset terminal)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart} {w : Budget}
  {a b : Strip.Point 2} {t₀ ε κ r k B : ℝ} {i : Family} {T : Angles → ℝ} {X : Angles → Point}

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T X)

def label (z : Angles) := (h.center z).val 0

theorem label_inside (z) : h.label z ∈ Ioo (a 0) (b 0) := by
  obtain ⟨_,_,_,_,tr⟩ := (h.sheet z).dynamics.cusp
  obtain ⟨_,_,_,V,hV,sub,_⟩ := (tr.contact _ (h.zero z)).1
  have mid := sub (mem_of_mem_nhds hV)
  exact ⟨sub_neg.mp mid.1,sub_pos.mp mid.2⟩

theorem at_label (z) : terminal T h.spacing (z,h.label z) = 0 :=
  (h.terminal_read (h.phase z)).trans (h.zero z)

theorem trace_nonneg (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (x : Base) (hx : x ∈ slab (a 0) (b 0)) :
    0 ≤ terminal T h.spacing x := by
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up
    (show x.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hx) x.1
  have eq := h.terminal_read phase
  rw [lab] at eq
  exact ((h.sheet x.1).last.nonneg y).trans_eq eq.symm

private def readJ : Q →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)

theorem approach (z : Angles) : Tendsto (fun r : ℝ => T z+r) (𝓝[<] 0) (𝓝[<] (h.trial z).T) := by
    rw [← h.time,h.stop,tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa only [add_zero] using
        ((tendsto_const_nhds (x := T z)).add (show Tendsto (fun r : ℝ => r) (𝓝[<] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact add_lt_of_neg_right (T z) (show r < 0 from hr)

theorem trace_rate
    (smooth : ∀ v ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.spacing v)
    (bound : ∀ v ∈ below T (a 0) (b 0), ‖fderiv ℝ (fderiv ℝ h.spacing) v‖ ≤ B)
    (z : Angles) {y : Icc a b} (hy : y.val 0 ∈ Ioo (a 0) (b 0))
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j) :
    clockFactor i*ε ≤ -(terminal T (fderiv ℝ h.spacing) (z,y.val 0) FullSine.et) ∧
    -(terminal T (fderiv ℝ h.spacing) (z,y.val 0) FullSine.et) ≤ fastFactor i*ε := by
  obtain ⟨_,_,_,_,v,_,_,diff,_⟩ := (h.sheet z).dynamics
  have lim := diff.jetLimit.tendsto_at y
  rw [h.time z,h.chart z,h.map z] at lim
  have stop : (h.trial z).T = T z := (h.time z).symm.trans (h.stop z)
  have step := h.approach z
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have sm (v) (hv : v ∈ below T (a 0) (b 0)) : ContDiffAt ℝ ∞ (fderiv ℝ h.spacing) v :=
    (smooth _ hv).fderiv_right (by simp)
  have top := ((Roof.uniform hτ h.floor sm bound).1.tendsto_at
    (show (z,y.val 0) ∈ slab (a 0) (b 0) from hy)).eval_const FullSine.et
  have obs := readJ.continuous.continuousAt.tendsto.comp (lim.comp step)
  have live : ∀ᶠ r : ℝ in 𝓝[<] 0, T z+r ∈ Ioo 0 (h.trial z).T :=
    step.eventually (Ioo_mem_nhdsLT (h.trial z).pos)
  have eq : terminal T (fderiv ℝ h.spacing) (z,y.val 0) FullSine.et = readJ (v y) := by
    refine tendsto_nhds_unique top (obs.congr' ?_)
    filter_upwards [live] with r hr
    let d := h.trial z
    let s := T z+r
    have hs : s ∈ Ico 0 d.T := ⟨hr.1.le,hr.2⟩
    have mem : (s,z,y.val 0) ∈ below T (a 0) (b 0) := ⟨hr.1,hr.2.trans_eq stop,hy⟩
    have path₁ : HasDerivAt (fun t : ℝ => ((t,z,y.val 0) : FullSine.X)) FullSine.et s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s (z,y.val 0))
    have first := ((smooth _ mem).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => ((t,z,y.val 0) : FullSine.X)) s path₁
    change HasDerivAt (fun t => h.spacing (t,z,y.val 0))
      (fderiv ℝ h.spacing (s,z,y.val 0) FullSine.et) s at first
    have path : HasDerivAt (fun t => atLabel t y) (Cartesian.e none) s := by
      simpa only [one_smul] using
        ((hasDerivAt_id' s).smul_const (Cartesian.e none)).add_const (Cartesian.spatial 2 y)
    have dd := ((d.data s hs y).2.2.2.1.self_of_nhds).differentiableAt (by simp)
    have dp := dd.hasFDerivAt.comp_hasDerivAt (f := fun t => atLabel t y) s path
    have second := readJ.hasFDerivAt.comp_hasDerivAt s dp
    change HasDerivAt (fun t => d.q.J (d.F (atLabel t y)))
      (readJ (jet [none] (state d.q ∘ d.F) (atLabel s y))) s at second
    have same : (fun t => h.spacing (t,z,y.val 0)) = (fun t => d.q.J (d.F (atLabel t y))) := by
      funext t
      rw [h.read_center phase,h.chart,h.map]
    rw [same] at first
    change readJ (jet [none] (state d.q ∘ d.F) (atLabel s y)) =
      fderiv ℝ h.spacing (inset T r (z,y.val 0)) FullSine.et
    rw [Roof.inset_eq]
    exact second.unique first
  rw [eq]
  exact diff.rate y


theorem normal_price (hr : 0 < r) (left : a 0 = -r) (right : b 0 = r)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (smooth : ∀ v ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.spacing v)
    (z : Angles) {s l : ℝ} (hs : s ∈ Ioo 0 (h.trial z).T) (hl : l ∈ Ioo (a 0) (b 0))
    (late : ∀ y : Icc a b, k < (jet [some 0,some 0] (state (h.trial z).q ∘
      (h.trial z).F) (atLabel s y)).2.1.1) :
    k < FullSchur.hess h.spacing (s,z,l) FullSine.ea FullSine.ea := by
  obtain ⟨y,_,phase⟩ := angle_label_at lo up (Ioo_subset_Icc_self hl) z
  let θ := fun j : Fin 2 => y.val j.succ
  have lab (t) (ht : t ∈ Icc (-r) r) : (Fin.cases t θ : Strip.Point 2) ∈ Icc a b := by
    rw [← left,← right] at ht
    constructor <;> intro j
    · cases j using Fin.cases with
      | zero => exact ht.1
      | succ j => exact y.property.1 _
    · cases j using Fin.cases with
      | zero => exact ht.2
      | succ j => exact y.property.2 _
  have smem : s < T z := hs.2.trans_eq ((h.time z).symm.trans (h.stop z))
  have lt : l ∈ Icc (-r) r := by rw [← left,← right]; exact Ioo_subset_Icc_self hl
  let y₀ : Icc a b := ⟨_,lab l lt⟩
  have near := ((h.trial z).data s ⟨hs.1.le,hs.2⟩ y₀).2.2.2.1.self_of_nhds
  have read (t) (ht : t ∈ Icc (-r) r) :
      h.spacing (s,z,t) = (h.trial z).q.J ((h.trial z).F (atLabel s (Fin.cases t θ))) := by
    have same := h.read_center (θ := z) (y := ⟨_,lab t ht⟩) (fun j => phase j) s
    rw [h.chart,h.map] at same
    exact same
  have sm := smooth (s,z,l) ⟨hs.1,smem,hl⟩
  have e := lifted_bend_eq (f := h.spacing) (t := s) (θ := z) (z := θ) (s := s)
    (q := (h.trial z).q) (F := (h.trial z).F)
    hr lt (sm.of_le (by decide)) near read
  exact (late y₀).trans_eq e.symm

theorem trace_bend (hr : 0 < r) (left : a 0 = -r) (right : b 0 = r)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (reg : ContDiff ℝ 1 T)
    (smooth : ∀ v ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.spacing v)
    (bound₂ : ∀ v ∈ below T (a 0) (b 0), ‖fderiv ℝ (fderiv ℝ h.spacing) v‖ ≤ B)
    (bound₃ : ∀ v ∈ below T (a 0) (b 0), ‖iteratedFDeriv ℝ (0+1+1+1) h.spacing v‖ ≤ B)
    (z : Angles) (l : ℝ) (hl : l ∈ Ioo (a 0) (b 0))
    (late : ∀ᶠ s in 𝓝[<] (h.trial z).T, ∀ y : Icc a b,
      k < (jet [some 0,some 0] (state (h.trial z).q ∘ (h.trial z).F) (atLabel s y)).2.1.1) :
    k ≤ fderiv ℝ (Roof.normal (terminal T (fderiv ℝ h.spacing))) (z,l) (0,1) := by
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have sm (v) (hv : v ∈ below T (a 0) (b 0)) : ContDiffAt ℝ ∞ (fderiv ℝ h.spacing) v :=
    (smooth _ hv).fderiv_right (by simp)
  have sm' (v) (hv : v ∈ below T (a 0) (b 0)) :
      ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ h.spacing)) v :=
    (sm _ hv).fderiv_right (by simp)
  have mem : (z,l) ∈ slab (a 0) (b 0) := hl
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at bound₃
  have der := Roof.terminal_deriv hτ h.floor reg sm bound₂ bound₃ mem
  have d := (ContinuousLinearMap.apply ℝ ℝ FullSine.ea).hasFDerivAt.comp (z,l) der
  let L := terminal T (fderiv ℝ (fderiv ℝ h.spacing))
  have eq : fderiv ℝ (Roof.normal (terminal T (fderiv ℝ h.spacing))) (z,l) (0,1) =
      L (z,l) FullSine.ea FullSine.ea := by
    rw [show Roof.normal (terminal T (fderiv ℝ h.spacing)) =
      (ContinuousLinearMap.apply ℝ ℝ FullSine.ea) ∘ terminal T (fderiv ℝ h.spacing) from rfl,
        d.fderiv]
    change L (z,l) (fderiv ℝ (Roof.graph T) (z,l) (0,1)) FullSine.ea = _
    rw [Roof.graph_apply (reg.differentiable le_rfl)]
    simp only [map_zero]
    rfl
  rw [eq]
  have lim := ((Roof.uniform hτ h.floor sm' bound₃).1.tendsto_at mem).eval_const FullSine.ea
  apply ge_of_tendsto (lim.eval_const FullSine.ea)
  have live : ∀ᶠ s : ℝ in 𝓝[<] (h.trial z).T, s ∈ Ioo 0 (h.trial z).T :=
    Ioo_mem_nhdsLT (h.trial z).pos
  filter_upwards [(h.approach z).eventually (live.and late)] with t ht
  rw [Roof.inset_eq]
  exact (h.normal_price hr left right lo up smooth z ht.1 hl ht.2).le

end CenteredPencil

/-- Graph regularity on the actual supporting cell. The curvature seed
is precisely the source comparison on that cell. No implicit branch,
angular root or compatible derivative at the terminal time is input. -/
theorem Budget.time_regular (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {X : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T X),
      0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      ContDiff ℝ 10 h.label ∧ ContDiff ℝ 11 T ∧
      ContDiffOn ℝ 11 (terminal T h.spacing) (slab (a 0) (b 0)) ∧
      ContDiffOn ℝ 10 (terminal T (fderiv ℝ h.spacing)) (slab (a 0) (b 0)) := by
  obtain ⟨C,_,price⟩ := w.common_bounds i
  filter_upwards [self_mem_nhdsWithin,w.time_c1 i,price,w.late_bend i hk] with ε he time cost bend
  change 0 < ε at he
  intro P u q₀ a b t₀ κ r c A T X h hr left right lo up src
  have reg := (time h lo up).1
  have pay := cost h hr left right lo up
  have sm (v) (hv : v ∈ below T (a 0) (b 0)) := (pay v hv).1
  have bound (v) (hv : v ∈ below T (a 0) (b 0)) := (pay v hv).2
  have second (v) (hv : v ∈ below T (a 0) (b 0)) : ‖fderiv ℝ (fderiv ℝ h.spacing) v‖ ≤ C := by
    have fee := bound v hv (0+1+1) (by decide)
    rwa [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at fee
  have third (v) (hv : v ∈ below T (a 0) (b 0)) := bound v hv (0+1+1+1) (by decide)
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have curve (x) (hx : x ∈ slab (a 0) (b 0)) :
      0 < fderiv ℝ (Roof.normal (terminal T (fderiv ℝ h.spacing))) x (0,1) := by
    have late := bend (h.trial x.1) (fun y => by
      rw [(h.trial x.1).source_bend y (src.smooth y) (src.field y)]
      exact src.curve y)
    exact hk.trans_le (h.trace_bend hr left right lo up reg sm second third x.1 x.2 hx late)
  have fall (z) : terminal T (fderiv ℝ h.spacing) (z,h.label z) FullSine.et < 0 :=
    neg_pos.mp ((mul_pos (clockFactor_pos i) he).trans_le
      (h.trace_rate sm second z (h.label_inside z) (h.phase z)).1)
  obtain ⟨label,clock⟩ := Roof.advance (n := 10) (by decide) hτ h.floor reg sm bound
    (h.trace_nonneg lo up) h.label_inside h.at_label curve fall
  refine ⟨label,clock,Roof.terminal_smooth 11 hτ h.floor clock sm bound,?_⟩
  apply Roof.terminal_smooth 10 hτ h.floor (clock.of_le (by decide))
    (B := C) (fun v hv => (sm v hv).fderiv_right (by simp))
  intro v hv j hj
  rw [norm_iteratedFDeriv_fderiv]
  exact bound v hv _ (Nat.succ_le_succ hj)

#print axioms CenteredPencil.trace_rate
#print axioms CenteredPencil.trace_bend
#print axioms Budget.time_regular
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
