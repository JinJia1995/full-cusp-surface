import MHDFourCusp.UniformPressure

/-!
# Changing to pressure as the independent variable

The definitions in this file use a total scalar inverse. Its values are
used only on the pressure rectangle, where the root lies strictly in
the incoming label interval. The formula defining V contains no division
by the spacing and supplies its value on the last time slice.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Pressure PlaneRays Set Filter Topology
open scoped ContDiff

structure Window (i : Family) (U : Field) (l t b x d r : ℝ) where
  ch : Chart i U l t b
  P : PressureJets i U l t b
  domain : MapsTo ch.state (closed l t b) oblique
  hit : Contact i U l t b x ch
  size : r ∈ Ioo (0:ℝ) (1/2)
  ne : d ≠ 0
  strip : Strip (ch.pressure d) (Ioc l t) b r
  slope : ∀ s ∈ Ioc l t, ∀ y ∈ Icc (b-r) (b+r),
    |deriv (fiber (ch.pressure d) s) y - 1| < 1/2

namespace Window
variable {i : Family} {U : Field} {l t b x d r : ℝ} {q : Point}
  (w : Window i U l t b x d r)

def A := inverse (w.ch.pressure d) b r
def H := vertical w.A
def Φ := w.ch.position 0 0 ∘ w.H
def Z := w.ch.state ∘ w.H
def μ := w.P.μ d
def J : Scalar := fun q => w.ch.position 1 0 (w.H q) / w.μ (w.H q)
def V : Field := fun q => regular i (row d) (w.Z q,w.ch.weakWave (w.H q))

include w

theorem center : (t,0) ∈ outgoing (Ioc l t) r :=
  ⟨right_mem_Ioc.mpr w.ch.start,neg_lt_zero.mpr (by linarith [w.size.1]),by linarith [w.size.1]⟩

theorem sub : incoming (Ioc l t) b r ⊆ closed l t b :=
  fun _ hq => ⟨hq.1,by linarith only [hq.2.1,w.size.2],by linarith only [hq.2.2,w.size.2]⟩

theorem maps : MapsTo w.H (outgoing (Ioc l t) r) (closed l t b) :=
  fun _ hq => w.sub (w.strip.maps hq)

theorem earlier (hq : q ∈ outgoing (Ioc l t) r) (ht : q.1 < t) :
    w.H q ∈ past l t b := ⟨⟨hq.1.1,ht⟩,(w.maps hq).2⟩

theorem at_zero : w.H (t,0) = (t,b) :=
  Prod.ext rfl (w.strip.at_center _ (right_mem_Ioc.mpr w.ch.start) (w.ch.central d))

theorem at_contact : w.Φ (t,0) = x ∧ w.Z (t,0) = w.ch.state (t,b) := by
  simp only [Φ,Z,Function.comp_apply,w.at_zero,w.hit.point,and_self]

theorem state_domain (hq : q ∈ outgoing (Ioc l t) r) : w.Z q ∈ oblique :=
  w.domain (w.maps hq)

theorem normalization (hq : q ∈ outgoing (Ioc l t) r) :
    row d (w.Z q - w.ch.state (t,b)) = q.2 := by
  rw [Z,Function.comp_apply,w.ch.row_eq]
  exact (w.strip.spec hq.1 (abs_lt.mpr hq.2).le).2.1

theorem physical (hq : q ∈ outgoing (Ioc l t) r) (ht : q.1 < t) :
    w.Φ q = X U i (w.H q) ∧ w.Z q = U (q.1,w.Φ q) := by
  have hp := w.earlier hq ht
  have he : w.Φ q = X U i (w.H q) := w.ch.trajectory.eq 0 0 hp
  refine ⟨he,?_⟩
  rw [he]
  exact w.ch.value.eq hp

theorem μ_bounds (hq : q ∈ outgoing (Ioc l t) r) :
    1/2 < w.μ (w.H q) ∧ w.μ (w.H q) < 3/2 := by
  have h := w.slope _ hq.1 (w.A q) (Ioo_subset_Icc_self (w.strip.maps hq).2)
  have he : deriv (fiber (w.ch.pressure d) q.1) (w.A q) = w.μ (w.H q) :=
    w.P.mu_eq w.ch d (w.maps hq)
  rw [he,abs_lt] at h
  constructor <;> linarith only [h.1,h.2]

theorem μ_pos (hq : q ∈ outgoing (Ioc l t) r) : 0 < w.μ (w.H q) :=
  lt_trans (by norm_num) (w.μ_bounds hq).1

theorem J_pos (hq : q ∈ outgoing (Ioc l t) r) (ht : q.1 < t) : 0 < w.J q := by
  have hp := w.earlier hq ht
  exact div_pos ((w.ch.pos _ hp).trans_eq (w.ch.trajectory.eq 1 0 hp).symm) (w.μ_pos hq)

theorem smooth_A : ContDiffOn ℝ ∞ w.A (outgoing (Ioc l t) r) :=
  w.strip.smooth_closed ((w.ch.smooth d).mono w.sub)

theorem smooth_H : ContDiffOn ℝ ∞ w.H (outgoing (Ioc l t) r) :=
  contDiffOn_fst.prodMk w.smooth_A

theorem smooth_Φ : ContDiffOn ℝ ∞ w.Φ (outgoing (Ioc l t) r) :=
  (w.ch.trajectory.smooth 0 0).comp w.smooth_H w.maps

theorem smooth_Z : ContDiffOn ℝ ∞ w.Z (outgoing (Ioc l t) r) :=
  w.ch.value.smooth.comp w.smooth_H w.maps

theorem smooth_J : ContDiffOn ℝ ∞ w.J (outgoing (Ioc l t) r) :=
  ((w.ch.trajectory.smooth 1 0).comp w.smooth_H w.maps).div
    ((w.P.mu_smooth d).comp w.smooth_H w.maps) (fun _ hq => (w.μ_pos hq).ne')

theorem smooth_V : ContDiffOn ℝ ∞ w.V (outgoing (Ioc l t) r) := by
  let g := fun z => (w.Z z,w.ch.weakWave (w.H z))
  have hg : ContDiffOn ℝ ∞ g (outgoing (Ioc l t) r) :=
    w.smooth_Z.prodMk (w.ch.other.smooth.comp w.smooth_H w.maps)
  intro z hz
  exact (regular_smooth (i := i) (z := g z) (w.state_domain hz)
    (row_ne i (w.state_domain hz).1 w.ne)).comp_contDiffWithinAt z (hg z hz)

theorem label_inverse (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivAt (fiber w.A q.1) (w.μ (w.H q))⁻¹ q.2 := by
  have he : deriv (fiber (w.ch.pressure d) q.1) (w.A q) = w.μ (w.H q) :=
    w.P.mu_eq w.ch d (w.maps hq)
  rw [←he]
  exact w.strip.inverse_deriv hq.1 (abs_lt.mpr hq.2)

theorem spacing (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivAt (fiber w.Φ q.1) (w.J q) q.2 := by
  have h := w.maps hq
  have hv := (w.ch.trajectory.label_derivative h.1 h.2 0 0).comp q.2 (w.label_inverse hq)
  rw [J,div_eq_mul_inv]
  exact hv

theorem state_label (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivAt (fun a => w.Z (q.1,a)) (normalized i (w.Z q) (row d) + w.J q • w.V q) q.2 := by
  have h := w.maps hq
  have hv := (w.ch.label h).scomp q.2 (w.label_inverse hq)
  have he := divide (row_ne i (w.state_domain hq).1 w.ne)
    (w.ch.state_split w.domain h) (by rw [w.P.mu_row w.ch d h]; exact (w.μ_pos hq).ne')
  rw [w.P.mu_row w.ch d h] at he
  have he' : (w.μ (w.H q))⁻¹ • w.ch.dz (w.H q) (0,1) =
      normalized i (w.Z q) (row d) + w.J q • w.V q := sub_eq_iff_eq_add'.mp he
  rw [←he']
  exact hv

theorem quotient (hq : q ∈ outgoing (Ioc l t) r) (ht : q.1 < t) :
    (w.J q)⁻¹ • (deriv (fun a => w.Z (q.1,a)) q.2 - normalized i (w.Z q) (row d)) =
      w.V q := by
  rw [(w.state_label hq).deriv,add_sub_cancel_left,inv_smul_smul₀ (w.J_pos hq ht).ne']

end Window
end MHDFourCusp.Terminal
end
