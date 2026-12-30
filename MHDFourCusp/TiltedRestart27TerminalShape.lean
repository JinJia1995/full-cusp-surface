import MHDFourCusp.TiltedMovingParameters
import MHDFourCusp.TiltedRestart27Normal

/-!
# The marked pressure label on each true terminal history

The slope and the second normal derivative here come from the
same full packed differential on the closed strip. This also
identifies the cubic coefficient before any limit in the data.
-/
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 11500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open CartesianEnergy.FiniteLimit (slopeJ upperFace verticalJ)
open Roof (Base below slab terminal follow attach)
open Lifted (readSpacing)
open scoped ContDiff

variable {ε t₀ κ k B : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

theorem CenteredPencil.read_normal
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (sf : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field x)
    (cf : ∀ x ∈ below T (a 0) (b 0), ‖fderiv ℝ (fderiv ℝ h.field) x‖ ≤ B)
    {L : ℝ}
    (sj : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.spacing x)
    (cj : ∀ x ∈ below T (a 0) (b 0), ‖fderiv ℝ (fderiv ℝ h.spacing) x‖ ≤ L)
    {x : Base} (hx : x ∈ slab (a 0) (b 0)) (v : X) :
    readSpacing (terminal T (fderiv ℝ h.field) x v) =
      terminal T (fderiv ℝ h.spacing) x v := by
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have field := ((Roof.uniform hτ h.floor
    (fun y hy => (sf y hy).fderiv_right (by simp)) cf).1.tendsto_at hx).eval_const v
  have spacing := ((Roof.uniform hτ h.floor
    (fun y hy => (sj y hy).fderiv_right (by simp)) cj).1.tendsto_at hx).eval_const v
  refine tendsto_nhds_unique
    ((readSpacing.continuous.continuousAt.tendsto.comp field).congr' ?_) spacing
  filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr hτ)] with r hr
  have mem := Roof.inset_mem h.floor hr hx
  have step := readSpacing.hasFDerivAt.comp _ ((sf _ mem).differentiableAt (by simp)).hasFDerivAt
  exact (DFunLike.congr_fun step.fderiv v).symm

private theorem velocity_deriv
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} {l r τ : ℝ} {x : Base}
    (hτ : 0 < τ) (lo : ∀ z, τ < T z) (reg : ContDiff ℝ 1 T)
    (sf : ∀ y ∈ below T l r, ContDiffAt ℝ ∞ f y)
    (cf : ∀ y ∈ below T l r, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B)
    (high : ∀ y ∈ below T l r, ‖iteratedFDeriv ℝ (0+1+1+1) f y‖ ≤ B)
    (mem : x ∈ slab l r) :
    HasFDerivAt (terminal T (fderiv ℝ f))
      ((terminal T (fderiv ℝ (fderiv ℝ f)) x).comp (fderiv ℝ (Roof.graph T) x)) x := by
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at high
  exact Roof.terminal_deriv hτ lo reg
    (fun v hv => (sf v hv).fderiv_right (by simp)) cf high mem

theorem CenteredPencil.slope_curvature
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y) (reg : ContDiff ℝ 1 T)
    (sf : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field x)
    (cf : ∀ x ∈ below T (a 0) (b 0), ‖fderiv ℝ (fderiv ℝ h.field) x‖ ≤ B)
    (high : ∀ x ∈ below T (a 0) (b 0), ‖iteratedFDeriv ℝ (0+1+1+1) h.field x‖ ≤ B)
    (z : Angles) :
    fderiv ℝ (slopeJ (attach T (fderiv ℝ h.field))) (z,h.label z) (0,1) = 6*h.betaStar z := by
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have mem : (z,h.label z) ∈ slab (a 0) (b 0) := h.label_inside z
  have term := velocity_deriv hτ h.floor reg sf cf high mem
  have slope := verticalJ.hasFDerivAt.comp _ term
  have id : slopeJ (attach T (fderiv ℝ h.field)) =
      verticalJ ∘ terminal T (fderiv ℝ h.field) := by
    funext x
    change verticalJ (attach T (fderiv ℝ h.field) (0,x)) = _
    rw [attach,if_neg (lt_irrefl _)]
    rfl
  rw [id,slope.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,Roof.graph_apply (reg.differentiable le_rfl)]
  simp only [map_zero]
  change (follow T h.label (fderiv ℝ (fderiv ℝ h.field)) z ea ea).2.1.1 = _
  rw [CenteredPencil.betaStar]
  ring

theorem Budget.terminal_shape (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      let g := attach T (fderiv ℝ h.field)
      (∀ x ∈ slab (a 0) (b 0), k ≤ fderiv ℝ (slopeJ g) x (0,1)) ∧
      ∀ z, slopeJ g (z,h.label z) = 0 ∧
        fderiv ℝ (slopeJ g) (z,h.label z) (0,1) = 6*h.betaStar z ∧
        clockFactor i*ε ≤ h.dStar z ∧ h.dStar z ≤ fastFactor i*ε := by
  obtain ⟨B,_,price⟩ := w.field_bounds i
  obtain ⟨L,_,pay⟩ := w.common_bounds i
  filter_upwards [price,pay,w.time_c1 i,w.late_bend i hk,self_mem_nhdsWithin]
    with ε field gap time bend pos
  change 0 < ε at pos
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src g
  have reg := (time h lo up).1
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have fi := field h started hr left right lo up
  have sp := gap h hr left right lo up
  have sf (x) (hx : x ∈ below T (a 0) (b 0)) := (fi x hx).1
  have sj (x) (hx : x ∈ below T (a 0) (b 0)) := (sp x hx).1
  have cf (x) (hx : x ∈ below T (a 0) (b 0)) := (fi x hx).2 (0+1+1) (by decide)
  have hf (x) (hx : x ∈ below T (a 0) (b 0)) := (fi x hx).2 (0+1+1+1) (by decide)
  have cj (x) (hx : x ∈ below T (a 0) (b 0)) := (sp x hx).2 (0+1+1) (by decide)
  have low (x) (hx : x ∈ below T (a 0) (b 0)) :=
    (sp x hx).2 (0+1) (by decide)
  have high (x) (hx : x ∈ below T (a 0) (b 0)) := (sp x hx).2 (0+1+1+1) (by decide)
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at cf cj low
  have read {x} (hx : x ∈ slab (a 0) (b 0)) (v : X) := h.read_normal sf cf sj cj hx v
  have same : EqOn (slopeJ g) (Roof.normal (terminal T (fderiv ℝ h.spacing))) (slab (a 0) (b 0)) := by
    intro x hx
    change verticalJ (attach T (fderiv ℝ h.field) (0,x)) = _
    rw [attach,if_neg (lt_irrefl _)]
    exact read hx ea
  constructor
  · intro x hx
    have germ : slopeJ g =ᶠ[𝓝 x] Roof.normal (terminal T (fderiv ℝ h.spacing)) :=
      eventually_of_mem ((Roof.open_slab _ _).mem_nhds hx) fun _ hy => same hy
    rw [germ.fderiv_eq (𝕜 := ℝ)]
    have late := bend (h.trial x.1) (fun y => by
      rw [(h.trial x.1).source_bend y (src.smooth y) (src.field y)]
      exact src.curve y)
    exact h.trace_bend hr left right lo up reg sj cj high x.1 x.2 hx late
  intro z
  have mem : (z,h.label z) ∈ slab (a 0) (b 0) := h.label_inside z
  have rate := h.trace_rate sj cj z (h.label_inside z) (h.phase z)
  have neg := neg_pos.mp ((mul_pos (clockFactor_pos i) pos).trans_le rate.1)
  have zero := Roof.critical_point (reg.differentiable le_rfl)
    (fun x hx => Roof.terminal_deriv hτ h.floor reg sj low cj hx)
    (h.trace_nonneg lo up) mem (h.at_label z) neg
  have fall : h.dStar z = -(terminal T (fderiv ℝ h.spacing) (z,h.label z) et) :=
    congrArg Neg.neg (read mem et)
  exact ⟨(same mem).trans zero.1,h.slope_curvature reg sf cf hf z,fall.symm ▸ rate⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.terminal_shape
