import MHDFourCusp.GeneralConvex

/-!
# Uniform chain rule for the first two label derivatives

A jet is the actual value and the two successive derivatives in one
fixed direction. We use the maximum norm of the product when comparing
the nonlinear and frozen states. There is no rescaling of the physical
state derivatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open scoped ContDiff

abbrev Triple (E : Type*) := E × E × E

namespace Triple

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E} {x : X} {g : E → F}

def dir (v : X) (f : X → E) (x : X) := fderiv ℝ f x v

def lift (v : X) (f : X → E) (x : X) : Triple E :=
  (f x,dir v f x,dir v (dir v f) x)

def map (g : E → F) (z : Triple E) : Triple F :=
  (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2 +
    fderiv ℝ (fderiv ℝ g) z.1 z.2.1 z.2.1)

theorem dir_smooth (v : X) (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (dir v f) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem lift_comp (v : X) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x)) :
    lift v (g ∘ f) x = map g (lift v f x) := by
  have h₁ := (hf.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have h₂ := (hg.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have he : dir v (g ∘ f) =ᶠ[𝓝 x] fun y => fderiv ℝ g (f y) (dir v f y) := by
    filter_upwards [h₁,hf.continuousAt.eventually h₂] with y hy hy'
    rw [dir,fderiv_comp y (hy'.differentiableAt le_rfl) (hy.differentiableAt le_rfl)]
    rfl
  have hd := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp
    x (hf.differentiableAt (by simp)).hasFDerivAt
  have hm := hd.clm_apply ((dir_smooth v hf).differentiableAt (by simp)).hasFDerivAt
  refine Prod.ext rfl (Prod.ext he.eq_of_nhds ?_)
  change fderiv ℝ (dir v (g ∘ f)) x v = _
  rw [he.fderiv_eq]
  change fderiv ℝ (fun y => ((fderiv ℝ g) ∘ f) y (dir v f y)) x v = _
  rw [hm.fderiv]
  rfl

theorem map_smooth {z : Triple E} (hg : ContDiffAt ℝ ∞ g z.1) :
    ContDiffAt ℝ ∞ (map g) z := by
  have h₁ := hg.fderiv_right (m := ∞) (by simp)
  have h₂ := h₁.fderiv_right (m := ∞) (by simp)
  have hx : ContDiffAt ℝ ∞ (fun z : Triple E => z.2.1) z :=
    contDiffAt_fst.comp _ contDiffAt_snd
  have hy : ContDiffAt ℝ ∞ (fun z : Triple E => z.2.2) z :=
    contDiffAt_snd.comp _ contDiffAt_snd
  exact (hg.comp z contDiffAt_fst).prodMk
    (((h₁.comp z contDiffAt_fst).clm_apply hx).prodMk
      (((h₁.comp z contDiffAt_fst).clm_apply hy).add
        (((h₂.comp z contDiffAt_fst).clm_apply hx).clm_apply hx)))

theorem lip [ProperSpace E] {K : Set E} (hk : IsCompact K) (hv : Convex ℝ K)
    (hg : ∀ u ∈ K, ContDiffAt ℝ ∞ g u) (M : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ x y : Triple E, x.1 ∈ K → y.1 ∈ K → ‖x‖ ≤ M → ‖y‖ ≤ M →
      ‖map g x - map g y‖ ≤ C * ‖x-y‖ := by
  let Q : Set (Triple E) := K ×ˢ Metric.closedBall (0 : E × E) M
  have hc : IsCompact Q := hk.prod (isCompact_closedBall _ _)
  have hq : Convex ℝ Q := hv.prod (convex_closedBall _ _)
  have h (z) (hz : z ∈ Q) := map_smooth (z := z) (hg _ hz.1)
  have hd : ContinuousOn (fderiv ℝ (map g)) Q := fun z hz =>
    ((h z hz).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hd
  filter_upwards [eventually_ge_atTop D] with C hC
  have mem (z : Triple E) (hz : z.1 ∈ K) (hm : ‖z‖ ≤ M) : z ∈ Q := by
    refine ⟨hz,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (le_max_right _ _).trans hm
  intro u v hu hv' hm hn
  exact hq.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h z hz).differentiableAt (by simp))
    (fun z hz => (hD z hz).trans hC) (mem v hv' hn) (mem u hu hm)

end Triple
end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.Triple.lift_comp
#print axioms MHDFourCusp.MHD.General.Triple.lip
