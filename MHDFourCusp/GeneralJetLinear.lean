import MHDFourCusp.GeneralJetTime
import MHDFourCusp.MixedUniform

/-!
# Algebra and traces of the label jet

Use fixed linear projections to read every slot of a physical
jet. Differentiation along a horizontal line agrees with ordinary
one-variable differentiation of its trace.
-/

set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section
namespace MHDFourCusp.MHD.General.Triple
open Filter Topology Set
open PlaneEquations (Point)
open scoped ContDiff

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E} {v x : X} {C : ℝ}

def linear (L : E →L[ℝ] F) (w : Triple E) : Triple F :=
  (L w.1,L w.2.1,L w.2.2)

theorem lift_linear (v : X) (L : E →L[ℝ] F) (hf : ContDiffAt ℝ ∞ f x) :
    lift v (L ∘ f) x = linear L (lift v f x) := by
  have h : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
  rw [lift_comp v hf L.contDiff.contDiffAt]
  simp [map,linear,h]

theorem lift_smul (v : X) (c : ℝ) (hf : ContDiffAt ℝ ∞ f x) :
    lift v (fun y => c • f y) x = c • lift v f x :=
  lift_linear v (c • ContinuousLinearMap.id ℝ E) hf

theorem lift_sub (v : X) {g : X → E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    lift v (fun y => f y - g y) x = lift v f x - lift v g x := by
  have ht := lift_linear v (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
    (hf.prodMk hg)
  have he : dir v (fun y => (f y,g y)) =ᶠ[𝓝 x] fun y => (dir v f y,dir v g y) := by
    filter_upwards [(hf.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with y h₁ h₂
    rw [dir,((h₁.differentiableAt le_rfl).hasFDerivAt.prodMk
      (h₂.differentiableAt le_rfl).hasFDerivAt).fderiv]
    rfl
  refine ht.trans (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact congrArg (fun z : E × E => z.1-z.2) he.eq_of_nhds
  change (fun z : E × E => z.1-z.2) (dir v (dir v (fun y => (f y,g y))) x) = _
  rw [(dir_congr v he).eq_of_nhds,dir,(((dir_smooth v hf).differentiableAt (by simp)).hasFDerivAt.prodMk
    ((dir_smooth v hg).differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem lift_const (v x : X) (w : E) : lift v (fun _ => w) x = (w,0,0) := by
  have he : dir v (fun _ => w) = fun _ => 0 := by funext; simp [dir]
  rw [lift,he]
  simp [dir]

theorem norm_le {w : Triple E} :
    ‖w‖ ≤ C ↔ ‖w.1‖ ≤ C ∧ ‖w.2.1‖ ≤ C ∧ ‖w.2.2‖ ≤ C :=
  max_le_iff.trans (and_congr_right fun _ => max_le_iff)

theorem scalar_le {w : Triple ℝ} :
    ‖w‖ ≤ C ↔ |w.1| ≤ C ∧ |w.2.1| ≤ C ∧ |w.2.2| ≤ C := by
  rw [norm_le]
  simp only [Real.norm_eq_abs]

theorem label_le {g : Point → ℝ} {z : Point} (h : ∀ k ≤ 2, |Mixed.label k g z| ≤ C) :
    ‖lift (0,1) g z‖ ≤ C :=
  scalar_le.mpr ⟨h 0 (by decide),h 1 (by decide),h 2 le_rfl⟩

def trace (g : ℝ → E) (a : ℝ) : Triple E := (g a,deriv g a,deriv (deriv g) a)

theorem lift_trace {g : Point → E} {t a : ℝ} (h : ContDiffAt ℝ ∞ g (t,a)) :
    lift (0,1) g (t,a) = trace (fun y => g (t,y)) a := by
  have hd (y) := (hasDerivAt_const (𝕜 := ℝ) y t).prodMk (hasDerivAt_id' y)
  have he : deriv (fun y => g (t,y)) =ᶠ[𝓝 a] fun y => dir (0,1) g (t,y) := by
    filter_upwards [(hd a).continuousAt.eventually
      ((h.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))] with y hy
    exact ((hy.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt y (hd y)).deriv
  refine Prod.ext rfl (Prod.ext he.eq_of_nhds.symm ?_)
  exact (((dir_smooth (0,1) h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a
    (hd a)).deriv.symm.trans he.deriv_eq.symm

end MHDFourCusp.MHD.General.Triple
end

#print axioms MHDFourCusp.MHD.General.Triple.lift_linear
#print axioms MHDFourCusp.MHD.General.Triple.lift_trace
