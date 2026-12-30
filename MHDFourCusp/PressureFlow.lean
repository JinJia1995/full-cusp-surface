import MHDFourCusp.PressureContact

/-!
# The ray in pressure coordinates

A fixed initial label does not, in general, give a fixed pressure label.
The scalar drift is computed from the regular remainder V. We first prove
the equation for the original time derivative, then differentiate the
pressure inverse. This avoids differentiating any singular quotient.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Pressure PlaneRays Set Filter Topology
open scoped ContDiff

variable {i : Family} {U : Field} {l t b x d r s : ℝ} {q : Point}

theorem smooth_transport (i : Family) {u : State} (hu : u ∈ oblique) :
    ContDiffAt ℝ ∞ (transport i) u :=
  ((eigenvalue_smooth i hu).smul contDiffAt_const).sub (symbol_smooth 0 hu.1)

theorem Chart.state_time (ch : Chart i U l t b) (hd : MapsTo ch.state (closed l t b) oblique)
    (hne : d ≠ 0) (hq : q ∈ closed l t b) :
    ch.dz q (1,0) = transport i (ch.state q)
      (regular i (row d) (ch.state q,ch.weakWave q)) := by
  have hv : ContDiffOn ℝ ∞ (fun q => regular i (row d) (ch.state q,ch.weakWave q))
      (closed l t b) := by
    intro z hz
    exact (regular_smooth (i := i) (z := (ch.state z,ch.weakWave z)) (hd hz)
      (row_ne i (hd hz).1 hne)).comp_contDiffWithinAt z
        ((ch.value.smooth.prodMk ch.other.smooth) _ hz)
  have ht : ContDiffOn ℝ ∞ (transport i ∘ ch.state) (closed l t b) := fun z hz =>
    (smooth_transport i (hd hz)).comp_contDiffWithinAt z (ch.value.smooth z hz)
  refine on_closed (f := fun z => ch.dz z (1,0))
    (ch.dz_smooth.clm_apply contDiffOn_const).continuousOn (ht.clm_apply hv).continuousOn ?_ hq
  intro z hz
  dsimp only [Function.comp_apply]
  rw [ch.in_past hz,ch.value.eq hz,ch.other.eq hz]
  exact plane_time (ch.ray z hz) (ch.live z hz) (row d)

theorem Chart.pressure_gradient (ch : Chart i U l t b) (d : ℝ) (hq : q ∈ closed l t b) :
    HasFDerivWithinAt (ch.pressure d) ((row d).comp (ch.dz q)) (closed l t b) q := by
  have hf := (ch.value.smooth.differentiableOn (by simp) q hq).hasFDerivWithinAt
  exact ((row d).hasFDerivAt.comp_hasFDerivWithinAt q
    (hf.sub_const (ch.state (t,b)))).congr (fun z _ => (ch.row_eq d z).symm) (ch.row_eq d q).symm

namespace Window
variable (w : Window i U l t b x d r)

def σ : Scalar := fun q => row d (transport i (w.Z q) (w.V q))
def ray (s : ℝ) := w.ch.pressure d (s,b)

theorem smooth_σ : ContDiffOn ℝ ∞ w.σ (outgoing (Ioc l t) r) := by
  have hf : ContDiffOn ℝ ∞ (transport i ∘ w.Z) (outgoing (Ioc l t) r) := fun z hz =>
    (smooth_transport i (w.state_domain hz)).comp_contDiffWithinAt z (w.smooth_Z z hz)
  exact (row d).contDiff.comp_contDiffOn (hf.clm_apply w.smooth_V)

theorem derivative_A (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivWithinAt (fun u => w.A (u,q.2)) (-w.σ q / w.μ (w.H q)) (Ioc l t) q.1 := by
  have hu : UniqueDiffOn ℝ (incoming (Ioc l t) b r) :=
    (uniqueDiffOn_Ioc _ _).prod isOpen_Ioo.uniqueDiffOn
  have hf := ((w.ch.pressure_gradient d (w.maps hq)).mono w.sub).fderivWithin
    (hu (w.H q) (w.strip.maps hq))
  have ha := w.strip.time_deriv (((w.ch.smooth d).mono w.sub).differentiableOn (by simp))
    hq.1 (abs_lt.mpr hq.2)
  have he : deriv (fiber (w.ch.pressure d) q.1) (w.A q) = w.μ (w.H q) :=
    w.P.mu_eq w.ch d (w.maps hq)
  refine ha.congr_deriv ?_
  change -fderivWithin ℝ _ _ (w.H q) (1,0) / deriv (fiber _ q.1) (w.A q) = _
  rw [hf,he,ContinuousLinearMap.comp_apply,w.ch.state_time w.domain w.ne (w.maps hq)]
  rfl

theorem derivative_H (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivWithinAt (fun u => w.H (u,q.2)) (1,-w.σ q / w.μ (w.H q)) (Ioc l t) q.1 :=
  (hasDerivWithinAt_id (𝕜 := ℝ) (x := q.1) (s := Ioc l t)).prodMk (w.derivative_A hq)

theorem line_maps (hq : q ∈ outgoing (Ioc l t) r) :
    MapsTo (fun u => w.H (u,q.2)) (Ioc l t) (closed l t b) :=
  fun u hu => w.maps (show (u,q.2) ∈ outgoing (Ioc l t) r from ⟨hu,hq.2⟩)

theorem front (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivWithinAt (fun u => w.Φ (u,q.2)) (eigenvalue i (w.Z q) - w.J q * w.σ q) (Ioc l t) q.1 := by
  have hv := (w.ch.trajectory.gradient 0 0 _ (w.maps hq)).comp_hasDerivWithinAt q.1
    (w.derivative_H hq) (w.line_maps hq)
  refine hv.congr_deriv ?_
  rw [Mixed.differential_apply,w.ch.flow w.domain (w.maps hq)]
  simp only [J,Z,Function.comp_apply]
  ring

theorem state_evolution (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivWithinAt (fun u => w.Z (u,q.2))
      (transport i (w.Z q) (w.V q) - w.σ q •
        (normalized i (w.Z q) (row d) + w.J q • w.V q)) (Ioc l t) q.1 := by
  have h := w.maps hq
  have hv := (w.ch.value.smooth.differentiableOn (by simp) _ h).hasFDerivWithinAt.comp_hasDerivWithinAt
    q.1 (w.derivative_H hq) (w.line_maps hq)
  have hs := (w.ch.label h).scomp q.2 (w.label_inverse hq)
  have hl := hs.unique (w.state_label hq)
  refine hv.congr_deriv ?_
  let m := w.μ (w.H q)
  change w.ch.dz (w.H q) (1,-w.σ q / m) = _
  have e : ((1,-w.σ q / m) : Point) = (1,0) + (-w.σ q / m) • ((0,1) : Point) := by
    ext <;> simp
  rw [e,map_add,map_smul,w.ch.state_time w.domain w.ne h,← hl]
  change transport i (w.Z q) (w.V q) + _ = _ -
    w.σ q • (m⁻¹ • w.ch.dz (w.H q) (0,1))
  rw [smul_smul,div_eq_mul_inv,neg_mul,neg_smul,sub_eq_add_neg]

theorem ray_inside (hs : s ∈ Ioc l t) : (s,w.ray s) ∈ outgoing (Ioc l t) r := by
  have he : |w.ray s| ≤ r/8 := w.strip.center s hs
  exact ⟨hs,abs_lt.mp (he.trans_lt (by linarith only [w.size.1]))⟩

theorem ray_identity (hs : s ∈ Ioc l t) : w.H (s,w.ray s) = (s,b) := by
  have hm := w.ray_inside hs
  exact Prod.ext rfl ((w.strip.spec hm.1 (abs_lt.mpr hm.2).le).2.2 b
    ⟨sub_le_self _ w.size.1.le,le_add_of_nonneg_right w.size.1.le⟩ rfl).symm

theorem ray_equation (hs : s ∈ Ioc l t) :
    HasDerivWithinAt w.ray (w.σ (s,w.ray s)) (Ioc l t) s := by
  have hq : (s,b) ∈ closed l t b := ⟨hs,middle _⟩
  have hd : HasDerivAt (fun u => (u,b)) (1,0) s :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hm : MapsTo (fun u => (u,b)) (Ioc l t) (closed l t b) := fun _ hu => ⟨hu,middle _⟩
  refine ((w.ch.pressure_gradient d hq).comp_hasDerivWithinAt s hd.hasDerivWithinAt hm).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply,w.ch.state_time w.domain w.ne hq,
    σ,Z,V,Function.comp_apply,w.ray_identity hs]

theorem ray_terminal : w.ray t = 0 := w.ch.central d

end Window
end MHDFourCusp.Terminal
end
