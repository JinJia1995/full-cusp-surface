import MHDFourCusp.Relabel

/-!
# The cusp in the pressure coordinate

At the double zero every derivative of the change of variables
except the first label derivative drops out. The time derivative
is taken from the incoming side.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.Window
open MHD MHD.PlaneEquations MHD.Pressure Set Filter Topology
open scoped ContDiff

variable {i : Family} {U : Field} {l t b x d r : ℝ}
  (w : Window i U l t b x d r)

theorem μ_middle : 1/2 < w.μ (t,b) ∧ w.μ (t,b) < 3/2 := by
  simpa only [w.at_zero] using w.μ_bounds w.center

theorem μ_label {a : ℝ} (ha : a ∈ inner b) :
    HasDerivAt (fiber w.μ t) (w.P.F 2 0 (t,a) / d) a :=
  (w.P.trace.label_derivative (right_mem_Ioc.mpr w.ch.start) ha 1 0).div_const d

theorem critical :
    w.J (t,0) = 0 ∧ deriv (fiber w.J t) 0 = 0 ∧
    deriv (deriv (fiber w.J t)) 0 = w.ch.position 3 0 (t,b) / (w.μ (t,b))^3 ∧
    0 < deriv (deriv (fiber w.J t)) 0 := by
  let J := fiber (w.ch.position 1 0) t
  let F := fiber (w.ch.pressure d) t
  let A := fiber w.A t
  have ht : t ∈ Ioc l t := right_mem_Ioc.mpr w.ch.start
  have hi : inner b ∈ 𝓝 b := isOpen_Ioo.mem_nhds (middle b)
  have hJ : ∀ᶠ y in 𝓝 b, DifferentiableAt ℝ J y :=
    eventually_of_mem hi fun _ hy => (w.ch.trajectory.label_derivative ht hy 1 0).differentiableAt
  have h₂ : deriv J =ᶠ[𝓝 b] fiber (w.ch.position 2 0) t :=
    eventually_of_mem hi fun _ hy => (w.ch.trajectory.label_derivative ht hy 1 0).deriv
  have h₃ : deriv (deriv J) b = w.ch.position 3 0 (t,b) :=
    h₂.deriv_eq.trans (w.ch.trajectory.label_derivative ht (middle b) 2 0).deriv
  have e : deriv F =ᶠ[𝓝 b] fiber w.μ t :=
    eventually_of_mem hi fun a ha => w.P.mu_eq w.ch d (q := (t,a)) ⟨ht,ha⟩
  have hd : ∀ᶠ y in 𝓝 b, DifferentiableAt ℝ (deriv F) y := by
    filter_upwards [hi,eventually_eventually_nhds.mpr e] with y hy he
    exact (w.μ_label hy).differentiableAt.congr_of_eventuallyEq he
  have hd' : DifferentiableAt ℝ (deriv (deriv F)) b := by
    refine ((w.P.trace.label_derivative ht (middle b) 2 0).div_const d).differentiableAt.congr_of_eventuallyEq ?_
    exact e.deriv.trans (eventually_of_mem hi fun _ hy => (w.μ_label hy).deriv)
  have h := w.strip.curvature ht (w.ch.central d) hJ hd hd' w.hit.zero
    (h₂.self_of_nhds.trans w.hit.stationary) (h₃.symm ▸ w.hit.curvature)
  let G := (fun y => J y / deriv F y) ∘ A
  have he : fiber w.J t =ᶠ[𝓝 0] G := by
    filter_upwards [isOpen_Ioo.mem_nhds w.center.2] with z hz
    have hh := w.maps (show (t,z) ∈ outgoing (Ioc l t) r from ⟨ht,hz⟩)
    exact congrArg (J (A z) / ·) (w.P.mu_eq w.ch d hh).symm
  refine ⟨he.self_of_nhds.trans h.1,he.deriv_eq.trans h.2.1,he.deriv.deriv_eq.trans ?_,
    h.2.2.2.trans_eq he.deriv.deriv_eq.symm⟩
  exact h.2.2.1.trans (by rw [h₃,show deriv (fiber (w.ch.pressure d) t) b = w.μ (t,b)
    from e.self_of_nhds])

/-- First take the derivative on the half-open interval where the
pressure inverse has been constructed. -/
theorem along_zero (k : ℕ) (hz : w.ch.position (k+1) 0 (t,b) = 0) :
    HasDerivWithinAt (fun s => w.ch.position k 0 (w.H (s,0)))
      (w.ch.position k 1 (t,b)) (Iic t) t := by
  have ha := w.strip.time_deriv (((w.ch.smooth d).mono w.sub).differentiableOn (by simp))
    (right_mem_Ioc.mpr w.ch.start) (abs_lt.mpr w.center.2)
  have hv := (hasDerivWithinAt_id (𝕜 := ℝ) (x := t) (s := Ioc l t)).prodMk ha
  have hm : MapsTo (fun s => w.H (s,0)) (Ioc l t) (closed l t b) :=
    fun s hs => w.maps (show (s,0) ∈ outgoing (Ioc l t) r from ⟨hs,w.center.2⟩)
  have hg := (w.ch.trajectory.gradient k 0 _ (hm (right_mem_Ioc.mpr w.ch.start))).comp_hasDerivWithinAt
    t (f := fun s => w.H (s,0)) hv hm
  simp only [w.at_zero,Mixed.differential_apply,hz,zero_mul,add_zero,mul_one] at hg
  exact hg.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE w.ch.start)

theorem front_speed :
    HasDerivWithinAt (fun s => w.Φ (s,0)) (eigenvalue i (w.ch.state (t,b))) (Iic t) t := by
  have he : w.ch.position 0 1 (t,b) = eigenvalue i (w.ch.state (t,b)) :=
    w.ch.flow w.domain (show (t,b) ∈ closed l t b from ⟨right_mem_Ioc.mpr w.ch.start,middle b⟩)
  rw [← he]
  exact w.along_zero 0 w.hit.zero

theorem compression :
    HasDerivWithinAt (fun s => w.J (s,0)) (w.ch.position 1 1 (t,b) / w.μ (t,b)) (Iic t) t ∧
    w.ch.position 1 1 (t,b) / w.μ (t,b) < 0 := by
  have hp : 0 < w.μ (t,b) := lt_trans (by norm_num) w.μ_middle.1
  refine ⟨?_,div_neg_of_neg_of_pos w.hit.compression hp⟩
  have hu : ContDiffOn ℝ ∞ (fun s => w.μ (w.H (s,0))) (Ioc l t) :=
    ((w.P.mu_smooth d).comp w.smooth_H w.maps).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ hs => ⟨hs,w.center.2⟩)
  have hd := (hu.differentiableOn (by simp) t (right_mem_Ioc.mpr w.ch.start)).hasDerivWithinAt
  have hx : w.μ (w.H (t,0)) ≠ 0 := (w.μ_pos w.center).ne'
  have hr := (w.along_zero 1 w.hit.stationary).div
    (hd.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE w.ch.start)) hx
  refine hr.congr_deriv ?_
  rw [w.at_zero,w.hit.zero,zero_mul,sub_zero]
  field_simp
  ring

end MHDFourCusp.Terminal.Window
end
