import MHDFourCusp.PhysicalEndpoint
import MHDFourCusp.RegularMixed

/-!
# Terminal estimates in a characteristic chart

To extend the spacing and its first two label derivatives one needs
bounds on their full differentials. Mixed derivatives through order
three provide these bounds. In particular we need no positive lower
bound on the spacing in this argument.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD MHD.PlaneEquations
open Interaction Localization.Profile
open scoped ContDiff NNReal

variable {i : Family} {U : Field} {X : Scalar} {K : Set State} {S : Set Point}
  {b C ε L T a d : ℝ} {N p : ℕ}

/-- These are precisely the regularity estimates used for the
one-sided traces of a magnetosonic family. -/
structure TerminalBounds (i : Family) (U : Field) (X : Scalar) (S : Set Point) : Prop where
  Jbound : Bounded S (PlaneEndpoint.J X)
  firstBound : Bounded S (fun t => deriv (PlaneEndpoint.J X t))
  secondBound : Bounded S (fun t => deriv (deriv (PlaneEndpoint.J X t)))
  Xbound : Bounded S (Function.curry X)
  vbound : Bounded S (PlaneEndpoint.V i U X)
  state_uniform : UniformContinuousOn (pulled U X) S
  weak_uniform : ∀ j, UniformContinuousOn (weak i U X j) S

namespace TerminalBounds

private theorem axes (l : Point →L[ℝ] ℝ) {A B : ℝ}
    (ht : |l (1,0)| ≤ A) (hx : |l (0,1)| ≤ B) : ‖l‖ ≤ A+B := by
  rw [← Real.norm_eq_abs] at ht hx
  refine l.opNorm_le_bound
    (add_nonneg ((norm_nonneg _).trans ht) ((norm_nonneg _).trans hx)) ?_
  intro v
  have he : v = v.1 • ((1,0):Point) + v.2 • ((0,1):Point) := by ext <;> simp
  calc
    ‖l v‖ = ‖v.1 • l (1,0) + v.2 • l (0,1)‖ := by
      rw [← map_smul,← map_smul,← map_add,← he]
    _ ≤ ‖v.1 • l (1,0)‖ + ‖v.2 • l (0,1)‖ := norm_add_le _ _
    _ ≤ (A+B)*‖v‖ := by
      rw [norm_smul,norm_smul,add_mul,mul_comm A,mul_comm B]
      exact add_le_add (mul_le_mul (norm_fst_le v) ht (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le v) hx (norm_nonneg _) (norm_nonneg _))

private theorem of_axes {f : Scalar} {A B : ℝ}
    (hd : ∀ q ∈ S, DifferentiableAt ℝ f q)
    (ht : ∀ q ∈ S, |fderiv ℝ f q (1,0)| ≤ A)
    (hx : ∀ q ∈ S, |fderiv ℝ f q (0,1)| ≤ B) : Bounded S (Function.curry f) := by
  refine ⟨⟨|A+B|,abs_nonneg _⟩,fun q hq => ⟨hd q hq,?_⟩⟩
  apply NNReal.coe_le_coe.mp
  exact (axes _ (ht q hq) (hx q hq)).trans (le_abs_self _)

private theorem congr {F : ℝ → ℝ → ℝ} {f : Scalar}
    (h : Bounded S (Function.curry f))
    (he : ∀ q ∈ S, Function.uncurry F =ᶠ[𝓝 q] f) : Bounded S F := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A,fun q hq => ⟨(he q hq).differentiableAt_iff.mpr (hA q hq).1,?_⟩⟩
  rw [(he q hq).fderiv_eq]
  exact (hA q hq).2

private theorem uniform {f : Scalar} (hc : Convex ℝ S) (h : Bounded S (Function.curry f)) :
    UniformContinuousOn f S := by
  obtain ⟨A,hA⟩ := h
  exact (hc.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun q hq => (hA q hq).1) (fun q hq => (hA q hq).2)).uniformContinuousOn

private theorem state_of_coord {V : Point → State}
    (h : ∀ l, UniformContinuousOn (fun z => V z l) S) : UniformContinuousOn V S := by
  rw [uniformContinuousOn_iff_restrict]
  have hp : UniformContinuous (fun z : S => fun l => V z l) :=
    uniformContinuous_pi.mpr fun l => uniformContinuousOn_iff_restrict.mp (h l)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot => ℝ)).symm.toContinuousLinearMap.uniformContinuous.comp hp

private theorem derivative_germ {F : ℝ → ℝ → ℝ} {f : Scalar} {q : Point}
    (he : Function.uncurry F =ᶠ[𝓝 q] f)
    (hs : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ f y) :
    Function.uncurry (fun t => deriv (F t)) =ᶠ[𝓝 q] Commuted.L f := by
  filter_upwards [eventually_eventually_nhds.mpr he,hs] with z hz hd
  have hu := (hasDerivAt_const (𝕜 := ℝ) z.2 z.1).prodMk (hasDerivAt_id' z.2)
  have eq : F z.1 =ᶠ[𝓝 z.2] fun y => f (z.1,y) :=
    Filter.EventuallyEq.comp_tendsto hz hu.continuousAt
  exact eq.deriv_eq.trans (hd.hasFDerivAt.comp_hasDerivAt z.2 hu).deriv

private theorem row (hm : ∀ q ∈ S, Mixed.Bounds i U X q N p C ε)
    (r : Mixed.Row) (k : ℕ) (hk : k + 1 ≤ N)
    (hd : ∀ q ∈ S, DifferentiableAt ℝ (Mixed.label k (r.obs i U X)) q) :
    Bounded S (Function.curry (Mixed.label k (r.obs i U X))) := by
  apply of_axes (A := C*r.scale p ε) (B := C*r.scale p ε) hd
  · exact fun q hq => hm q hq r k 1 hk
  · intro q hq
    have h := hm q hq r (k+1) 0 hk
    rw [Mixed.part,Commuted.T_zero,Mixed.label_succ'] at h
    exact h

/-- The mixed derivative on the row labelled spacing agrees with
the derivative of the curried function near every point, including
the lateral faces. Four derivatives of the chart suffice here. -/
theorem of_speed {B : ℝ} (hc : Convex ℝ S)
    (hu : ∀ q ∈ S, SolutionAt b U (graph X q))
    (hr : ∀ q ∈ S, CharacteristicAt i U X q)
    (hs : ∀ q ∈ S, ContDiffAt ℝ 4 X q)
    (hb : ∀ q ∈ S, |eigenvalue i (pulled U X q)| ≤ B)
    (hN : 3 ≤ N) (hm : ∀ q ∈ S, Mixed.Bounds i U X q N p C ε) :
    TerminalBounds i U X S := by
  have hJ (q) (hq : q ∈ S) : ContDiffAt ℝ 3 (Interaction.spacing X) q :=
    ((hs q hq).fderiv_right (m := 3) (by decide)).clm_apply contDiffAt_const
  have h₁ (q) (hq : q ∈ S) : ContDiffAt ℝ 2 (Commuted.L (Interaction.spacing X)) q :=
    ((hJ q hq).fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const
  have h₂ (q) (hq : q ∈ S) : ContDiffAt ℝ 1 (Commuted.L (Commuted.L (Interaction.spacing X))) q :=
    ((h₁ q hq).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  have e₁ (q) (hq : q ∈ S) :
      Function.uncurry (fun t => deriv (PlaneEndpoint.J X t)) =ᶠ[𝓝 q] Commuted.L (Interaction.spacing X) :=
    derivative_germ EventuallyEq.rfl (((hJ q hq).eventually (by decide)).mono
      fun _ h => h.differentiableAt (by decide))
  have e₂ (q) (hq : q ∈ S) :
      Function.uncurry (fun t => deriv (deriv (PlaneEndpoint.J X t))) =ᶠ[𝓝 q]
        Commuted.L (Commuted.L (Interaction.spacing X)) :=
    derivative_germ (e₁ q hq) (((h₁ q hq).eventually (by decide)).mono
      fun _ h => h.differentiableAt (by decide))
  have graph_diff (q) (hq : q ∈ S) :=
    (graph_hasFDerivAt (hr q hq).diff).differentiableAt
  have wave_diff (j : Family) (q) (hq : q ∈ S) : DifferentiableAt ℝ (wave U j ∘ graph X) q :=
    (component_differentiable (hu q hq).smooth ((hu q hq).row_diff j) (0,1)).comp _
      (graph_diff q hq)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact row hm .spacing 0 (by omega) fun q hq =>
      spacing_differentiable (hr q hq).smooth
  · exact congr (row hm .spacing 1 (by omega) fun q hq =>
      (h₁ q hq).differentiableAt (by decide)) e₁
  · exact congr (row hm .spacing 2 hN fun q hq => (h₂ q hq).differentiableAt le_rfl) e₂
  · refine of_axes (A := B) (B := C*1) (fun q hq => (hr q hq).diff) ?_ ?_
    · intro q hq
      rw [(hr q hq).flow.self_of_nhds]
      exact hb q hq
    · exact fun q hq => hm q hq .spacing 0 0 (by omega)
  · exact row hm .amplitude 0 (by omega) fun q hq =>
      (spacing_differentiable (hr q hq).smooth).mul (wave_diff i q hq)
  · apply state_of_coord
    intro l
    apply uniform hc
    refine of_axes (A := C*(Mixed.Row.stateTime l).scale p ε)
      (B := C*(Mixed.Row.stateLabel l).scale p ε) ?_ ?_ ?_
    · intro q hq
      exact ((coord_smooth l (pulled U X q)).differentiableAt (by simp)).comp q
        ((hu q hq).diff.comp q (graph_diff q hq))
    · exact fun q hq => hm q hq (.stateTime l) 0 0 (by omega)
    · exact fun q hq => hm q hq (.stateLabel l) 0 0 (by omega)
  · intro j
    apply uniform hc
    apply row hm (.weak j) 0 (by omega)
    intro q hq
    change DifferentiableAt ℝ (weak i U X j) q
    by_cases hj : j = i
    · subst j
      rw [weak_self]
      exact differentiableAt_const _
    rw [weak_eq hj]
    exact wave_diff j q hq

/-- Compactness in the oblique region supplies the only bound not
already included in the chart estimates, the speed of the ray. -/
theorem of_compact (hc : Convex ℝ S) (hk : IsCompact K) (ho : K ⊆ oblique)
    (hu : ∀ q ∈ S, SolutionAt b U (graph X q))
    (hr : ∀ q ∈ S, CharacteristicAt i U X q)
    (hs : ∀ q ∈ S, ContDiffAt ℝ 4 X q)
    (hv : ∀ q ∈ S, pulled U X q ∈ K)
    (hN : 3 ≤ N) (hm : ∀ q ∈ S, Mixed.Bounds i U X q N p C ε) :
    TerminalBounds i U X S := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f := eigenvalue i)
    (fun u h => (eigenvalue_smooth i (ho h)).continuousAt.continuousWithinAt)
  apply of_speed (B := B) hc hu hr hs _ hN hm
  intro q hq
  rw [← Real.norm_eq_abs]
  exact hB _ (hv q hq)

theorem rectangle (hk : IsCompact K) (ho : K ⊆ oblique)
    (hu : ∀ q ∈ Ico L T ×ˢ Icc a d, SolutionAt b U (graph X q))
    (hr : ∀ q ∈ Ico L T ×ˢ Icc a d, CharacteristicAt i U X q)
    (hs : ∀ q ∈ Ico L T ×ˢ Icc a d, ContDiffAt ℝ 4 X q)
    (hv : ∀ q ∈ Ico L T ×ˢ Icc a d, pulled U X q ∈ K)
    (hm : ∀ q ∈ Ico L T ×ˢ Icc a d, Mixed.Bounds i U X q 6 3 C ε) :
    TerminalBounds i U X (Ico L T ×ˢ Icc a d) :=
  of_compact ((convex_Ico _ _).prod (convex_Icc _ _)) hk ho hu hr hs hv (by decide) hm

/-- Application to the actual forward chart. To specify the portion
of the chart covered by a regular solution we require both membership
of the event in the development and recovery of its starting label. -/
theorem of_estimates {R : ℝ → ℝ} {τ A : ℝ}
    (h : Estimates R U K N p τ A L ε C) (hN : 3 ≤ N) (hc : Convex ℝ S)
    (hs : ∀ q ∈ S, PlaneFlow.Below R (graph (PlaneRays.X U i) q))
    (ha : ∀ q ∈ S, PlaneRays.α U i (graph (PlaneRays.X U i) q) = q.2)
    (ht : ∀ q ∈ S, τ ≤ q.1) (hw : ∀ q ∈ S, |q.2| ≤ A) :
    TerminalBounds i U (PlaneRays.X U i) S := by
  let x := PlaneRays.X U i
  have hq (q) (hq : q ∈ S) : Bootstrap.q (PlaneRays.α U) i (graph x q) = q :=
    Prod.ext rfl (ha q hq)
  apply of_speed (b := 1) (B := 2) (p := p) (C := C) (ε := ε) hc
    (fun q hq => h.bg.physical _ (hs q hq)) _ _ (fun q hq => (h.speed i (hs q hq)).le) hN
  · intro q hmem
    have h₁ := h.late _ (hs q hmem) (ht q hmem)
    have h₂ := h₁.strip i (by rw [ha q hmem]; exact hw q hmem)
    exact hq q hmem ▸ h₂
  · intro q hmem
    have h₁ : CharacteristicAt i U x (Bootstrap.q (PlaneRays.α U) i (graph x q)) :=
      h.bg.characteristic i (hs q hmem)
    rwa [hq q hmem] at h₁
  · intro q hmem
    have h₁ : ContDiffAt ℝ ∞ x (Bootstrap.q (PlaneRays.α U) i (graph x q)) :=
      ((h.bg.velocity i).travel (hs q hmem)).smooth
    rw [hq q hmem] at h₁
    exact h₁.of_le (by decide)

end TerminalBounds
end MHDFourCusp.Regional
end
