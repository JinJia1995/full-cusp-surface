import MHDFourCusp.GeneralWindow
import MHDFourCusp.GeneralConvex

/-!
# Uniform comparison of actual labels with the frozen rays

A speed estimate integrated from the common initial line controls
the displacement of every ray. Comparing two displacements at the
same event controls the moving label in a different family.
-/

set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace MHDFourCusp.MHD.General
open PlaneEquations (Point)
open Set Filter Topology
open PlaneFlow (Below)
open PlaneRays (Profile Background X α event Y)
open scoped ContDiff

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {φ : ℝ → State}
    {b τ C ε M L R G : ℝ} {N : ℕ} {z : Point}

theorem drift (bg : Background T U b K) (hz : Below T z) (i : Family)
    (hh : ∀ t ∈ Ico 0 z.1, |PlaneRays.along U i z i t - c b i| ≤ L) :
    |z.2 - (α U i z + c b i * z.1)| ≤ L * z.1 := by
  let f := fun t => Y U i z t - c b i * t
  let g := fun t => PlaneRays.along U i z i t - c b i
  have hd (t) (ht : t ∈ Icc 0 z.1) : HasDerivWithinAt f (g t) (Icc 0 z.1) t := by
    have he := (bg.ray_ode i hz ht).sub ((hasDerivAt_id' t).const_mul (c b i))
    rw [mul_one] at he
    exact he.hasDerivWithinAt
  have hb (t) (ht : t ∈ Ico 0 z.1) : ‖g t‖ ≤ L := by rw [Real.norm_eq_abs]; exact hh t ht
  have hv := norm_image_sub_le_of_norm_deriv_le_segment' hd hb z.1 (right_mem_Icc.mpr hz.1)
  change |z.2 - (α U i z + c b i * z.1)| ≤ _
  have he : Y U i z z.1 = z.2 := (bg.velocity i).at_end hz
  have ha : Y U i z 0 = α U i z := (bg.velocity i).initial hz
  rw [Real.norm_eq_abs,sub_zero] at hv
  unfold f at hv
  rw [he,ha,mul_zero,sub_zero,sub_sub,add_comm (c b i * z.1)] at hv
  exact hv

namespace Window
variable (h : Window T K U b φ R N τ M C ε)
include h

def shiftCost (G L M τ : ℝ) := L*(StrongEstimate.total G*(2*M)*τ + M)*τ

theorem position (co : StrongEstimate.Coeff K G) (hbk : background b ∈ K)
    (hL : 0 ≤ L) (hl : ∀ i, ∀ u ∈ K, ∀ v ∈ K,
      |eigenvalue i u - eigenvalue i v| ≤ L * ‖u-v‖)
    (hz : Below T z) (ht : z.1 ≤ τ) (i : Family) :
    |z.2 - (α U i z + c b i * z.1)| ≤ shiftCost G L M τ * ε := by
  have he := h.pos
  have hG := co.total_nonneg
  have hM := h.bound
  have hτ := h.time
  have hh (t) (h₁ : t ∈ Ico 0 z.1) :
      |PlaneRays.along U i z i t - c b i| ≤ L*((StrongEstimate.total G*(2*M)*τ + M)*ε) := by
    have hy := h.bg.event_below i hz (Ico_subset_Icc_self h₁)
    exact (hl i _ (h.bg.states _ hy) _ hbk).trans
      (mul_le_mul_of_nonneg_left (h.state co hy (h₁.2.le.trans ht)) hL)
  exact (drift h.bg hz i hh).trans
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by unfold shiftCost; ring))

theorem label_shift (co : StrongEstimate.Coeff K G) (hbk : background b ∈ K)
    (hL : 0 ≤ L) (hl : ∀ i, ∀ u ∈ K, ∀ v ∈ K,
      |eigenvalue i u - eigenvalue i v| ≤ L * ‖u-v‖)
    (hz : Below T z) (ht : z.1 ≤ τ) (i j : Family) {t : ℝ} (hs : t ∈ Icc 0 z.1) :
    |α U j (event U i z t) - (α U i z + (c b i - c b j)*t)| ≤
      2 * shiftCost G L M τ * ε := by
  have hy := h.bg.event_below i hz hs
  have hi := h.position co hbk hL hl hy (hs.2.trans ht) i
  have hj := h.position co hbk hL hl hy (hs.2.trans ht) j
  rw [h.bg.own_label i hz hs] at hi
  simp only [event] at hi hj ⊢
  rw [abs_le] at hi hj ⊢
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]

end Window
end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.Window.label_shift
