import MHDFourCusp.NativeStep
import MHDFourCusp.PlaneEquations

/-!
# A plane solve with a passive transverse parameter

For the auxiliary equation set both transverse matrices to zero.
Project the longitudinal operator on the four moving components on
both sides. Symmetry is preserved because the metric is diagonal.
The resulting solution keeps the other components fixed by the time
equation. Hence on each parameter slice it solves the plane MHD system.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.PlaneStep
open Cusp Cusp.Cartesian Cusp.FullAtlas
open Cauchy.Native PlaneEquations PlaneBlock
open Set Filter
open scoped ContDiff Topology
noncomputable section

def mask (j : Slot) : ℝ :=
  if j = mag 0 ∨ j = S ∨ j = v 2 ∨ j = mag 2 then 0 else 1

def project : State →L[ℝ] State :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => mask j • coord j))

theorem project_apply (z : State) (j : Slot) : project z j = mask j * z j := rfl

theorem project_tangent (z : State) : project z ∈ tangent := by
  simp [mem_tangent,project_apply,mask]

theorem project_eq {z : State} (hz : z ∈ tangent) : project z = z := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := (mem_tangent z).mp hz
  apply PiLp.ext
  intro i
  rw [project_apply,mask]
  split
  · rename_i h
    rcases h with rfl|rfl|rfl|rfl <;> simp [h₀,h₁,h₂,h₃]
  · simp

theorem project_adj (u z w : State) : metric u (project z) w = metric u z (project w) := by
  rw [metric_apply,metric_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [project_apply,project_apply]
  ring

def block (u : State) : State →L[ℝ] State :=
  project.comp ((MHD.longitudinal u).comp project)

theorem block_eq {u z : State} {b : ℝ} (hu : Plane b u) (hz : z ∈ tangent) :
    block u z = MHD.longitudinal u z := by
  change project (MHD.longitudinal u (project z)) = _
  rw [project_eq hz,project_eq (tangent_preserved hu.2.2.2 hz)]

theorem symmetric : Branch.Symmetric block (fun _ : Fin 2 => fun _ => 0) metric Ω where
  domain := domain_open
  metric := MHD.symmetric.metric
  positive := MHD.symmetric.positive
  symmetry := MHD.symmetric.symmetry
  longitudinal := fun u hu =>
    contDiffAt_const.clm_comp ((MHD.symmetric.longitudinal u hu).clm_comp contDiffAt_const)
  transverse := fun _ _ _ => contDiffAt_const
  adjA := by
    intro u hu z w
    change metric u (project (MHD.longitudinal u (project z))) w =
      metric u z (project (MHD.longitudinal u (project w)))
    rw [project_adj,MHD.symmetric.adjA u hu,← project_adj u z]
  adjD := by intro i u hu z w; simp

abbrev reducedStep := Step block (fun _ : Fin 2 => fun _ => 0)
def atY (U : Cauchy.Field) (y : Y 2) (z : Point) := U (event z.1 z.2 y)

theorem atY_smooth {U : Cauchy.Field} (h : ContDiff ℝ ∞ U) (y : Y 2) :
    ContDiff ℝ ∞ (atY U y) :=
  h.comp (((contDiff_fst.smul contDiff_const).add
    (contDiff_snd.smul contDiff_const)).add contDiff_const)

theorem atY_deriv {U : Cauchy.Field} (h : ContDiff ℝ ∞ U) (y : Y 2) (z : Point) :
    fderiv ℝ (atY U y) z (1,0) = fderiv ℝ U (event z.1 z.2 y) (e none) ∧
    fderiv ℝ (atY U y) z (0,1) = fderiv ℝ U (event z.1 z.2 y) (e (some 0)) := by
  let f := fun z : Point => event z.1 z.2 y
  have d : HasFDerivAt f
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e none)) +
       ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e (some 0)))) z :=
    (((hasFDerivAt_fst (𝕜 := ℝ)).smul_const (e none)).add
      (hasFDerivAt_snd.smul_const (e (some 0)))).add_const _
  change fderiv ℝ (U ∘ f) z _ = _ ∧ fderiv ℝ (U ∘ f) z _ = _
  rw [fderiv_comp z (h.differentiable (by simp) _) d.differentiableAt, d.fderiv]
  simp [f]

variable {G : Set State} {r : ℝ} {g U : Cauchy.Field}

theorem atY_equation (h : reducedStep G r g U) (y : Y 2) {z : Point} (hz : |z.1| < r) :
    fderiv ℝ (atY U y) z (1,0) + block (atY U y z) (fderiv ℝ (atY U y) z (0,1)) = 0 := by
  rw [(atY_deriv h.smooth y z).1, (atY_deriv h.smooth y z).2]
  have he := h.equation (event z.1 z.2 y) (by simpa)
  simpa [Reg.PhysicalEquation,directions,Chain.directional,atY] using he

theorem frozen (h : reducedStep G r g U) (y : Y 2) (i : Slot)
    (hi : mask i = 0) {z : Point} (hz : |z.1| < r) :
    atY U y z i = g (event 0 z.2 y) i := by
  let F (t : ℝ) := coord i (atY U y (t,z.2))
  have hd (t : ℝ) (ht : t ∈ Ioo (-r) r) : HasDerivAt F 0 t := by
    have line : HasDerivAt (fun s => (s,z.2)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
    have d := ((atY_smooth h.smooth y).differentiable (by simp) (t,z.2)).hasFDerivAt
    have hf := (coord i).hasFDerivAt.comp_hasDerivAt t (d.comp_hasDerivAt t line)
    have he := congrArg (coord i) (atY_equation h y (z := (t,z.2)) (abs_lt.mpr ht))
    rw [map_add,map_zero] at he
    have heq : coord i (fderiv ℝ (atY U y) (t,z.2) (1,0)) = 0 := by
      simpa [block,project_apply,hi] using he
    rw [heq] at hf
    exact hf
  have hr : 0 < r := (abs_nonneg _).trans_lt hz
  have hh := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt)
    (C := 0) (fun t ht => by rw [(hd t ht).deriv,norm_zero])
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩)
    (show z.1 ∈ Ioo (-r) r from abs_lt.mp hz)
  rw [zero_mul] at hh
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))).trans (congrArg (coord i) (h.trace (event 0 z.2 y) (time_event _ _ _)))

theorem plane (h : reducedStep G r g U) (y : Y 2) {b : ℝ}
    (hg : ∀ x, Plane b (g (event 0 x y))) {z : Point} (hz : |z.1| < r) :
    Plane b (atY U y z) := by
  have hr := hg z.2
  exact ⟨(frozen h y (mag 0) (by simp [mask]) hz).trans hr.1,
    (frozen h y S (by simp [mask]) hz).trans hr.2.1,
    (frozen h y (v 2) (by simp [mask]) hz).trans hr.2.2.1,
    (frozen h y (mag 2) (by simp [mask]) hz).trans hr.2.2.2⟩

theorem solution (h : reducedStep G r g U) (y : Y 2) {b : ℝ}
    (hg : ∀ x, Plane b (g (event 0 x y))) (hG : G ⊆ oblique)
    {z : Point} (hz : |z.1| < r) :
    atY U y z ∈ G ∧ SolutionAt b (atY U y) z := by
  have here : atY U y z ∈ G := h.safe _ (by simpa)
  have ne (p : Point) (hp : |p.1| < r) : ∀ᶠ q in 𝓝 p, |q.1| < r :=
    continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hp)
  have pl (p : Point) (hp : |p.1| < r) : ∀ᶠ q in 𝓝 p, Plane b (atY U y q) :=
    (ne p hp).mono fun _ hq => plane h y hg hq
  have sm := atY_smooth h.smooth y
  refine ⟨here,(sm.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt,hG here,pl z hz,?_⟩
  filter_upwards [ne z hz] with p hp
  have he := atY_equation h y hp
  have ht := derivative_tangent (sm.differentiable (by simp) p) (pl p hp)
  rw [block_eq (plane h y hg hp) (ht (0,1))] at he
  exact (reduced_iff (plane h y hg hp) (ht (1,0)) (ht (0,1))).mp he

end
end MHDFourCusp.MHD.PlaneStep
