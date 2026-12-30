import MHDFourCusp.TiltedJointCurl
import MHDFourCusp.SmallBracket

/-!
# Recovering the physical jet from the two top tests

We apply the pressure row to B before estimating it. The result gives
the whole ratio kᵢ/J, including its denominator. This is needed when
the differentiated polarization is tested against the top column.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis dy)
open PressureEnergy (Col Coeff)
open SmallBracket (act scale pair)
open Recovery.Product

variable (k : Cut)

def readout (α : Word) (x : Point) := k.W α (k.F x)
def Z (α : Word) (x : Point) := (Top.c k.q (k.F x)).Z (k.readout α x)
def Y (α : Word) (x : Point) := Corrected.B (Top.c k.q (k.F x)) (k.readout α x)
def radius (α : Word) (x : Point) := ‖(k.Z α x,k.Y α x)‖
def recovery (M P : ℝ) := max P (max (Real.sqrt M * (1 + 2*P*(1 + P^2))) (1 + 2*P^2))

theorem recovery_nonneg (M P : ℝ) : 0 ≤ recovery M P :=
  le_max_of_le_right (le_max_of_le_right (by positivity))

variable {k} {x : Point} {m ε M L c P A B K C : ℝ}
namespace AtPoint
variable (h : k.AtPoint ε M L x)
include h

theorem gauge (α : Word) :
    k.q.e.ℓ (k.readout α x).v = 0 ∧ ∀ i, k.q.e.ℓ ((k.readout α x).w i) = 0 := by
  have hc : k.readout α x = StripNorm.column (pulledStateJet k.q k.F α x) :=
    entranceWordColumn_at k.q k.t k.d₀ k.g α x h.clock h.inverse
  have hz (T : Q →L[ℝ] State) (h₀ : ∀ᶠ y in 𝓝 x, k.q.e.ℓ (T (state k.q (k.F y))) = 0) :
      k.q.e.ℓ (T (pulledStateJet k.q k.F α x)) = 0 :=
    (jet_linear h.smooth (k.q.e.ℓ.comp T) α).symm.trans
      ((jet_congr (g := fun _ => (0:ℝ)) h₀ α).self_of_nhds.trans (jet_zero α))
  rw [hc]
  refine ⟨hz residual (h.valid.mono fun _ hv => hv.base.residual),?_⟩
  intro i
  have hy : PressureRows.label (dy i) = 0 := by
    change Cartesian.e (some i.succ) (some 0) = 0
    simp [Cartesian.e]
  exact hz (transverseState i) (h.valid.mono fun _ hv => (hv.gauge (dy i)).self_of_nhds.trans hy)

theorem invert (α : Word) :
    ‖(k.readout α x).v‖ ≤ Real.sqrt M * ‖(Top.c k.q (k.F x)).M (k.readout α x).v‖ := by
  obtain ⟨e,U,he,g,hu⟩ := h.test
  obtain ⟨a,ha,hb⟩ := g.estimates
  obtain ⟨hw,hl⟩ := hb _ hu h.valid.self_of_nhds.positive.le h.spacing
  have hv := (h.gauge α).1
  rw [he] at hv
  change ε⁻¹ * e.ℓ (k.readout α x).v = 0 at hv
  have hv' := (mul_eq_zero.mp hv).resolve_left (inv_ne_zero h.positive.ne')
  have hn := Real.sqrt_le_sqrt (hw.normal_sq (u := k.readout α x) ha hl hv').reverse
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (zero_le_one.trans g.major),
    Real.sqrt_sq (norm_nonneg _)] at hn
  change _ ≤ Real.sqrt M * ‖((symbols k.q.e).coeff (state k.q (k.F x))).M (k.readout α x).v‖
  rw [he]
  exact hn

end AtPoint

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem ratio (α : Word) (i : Axis) :
    |(k.readout α x).k i / k.q.J (k.F x)| ≤ P / ε * k.radius α x := by
  have a := h.point.valid.self_of_nhds.base
  have hb : ‖k.Y α x i‖ ≤ k.radius α x :=
    (norm_le_pi_norm (k.Y α x) i).trans (norm_snd_le (k.Z α x,k.Y α x))
  have he : (k.readout α x).k i / k.q.J (k.F x) = -k.q.e.ℓ (k.Y α x i) :=
    Corrected.recover_ratio (Top.c k.q (k.F x)) _ i a.normalized a.residual ((h.point.gauge α).2 i)
  rw [he,abs_neg,← Real.norm_eq_abs]
  have hl := h.transport.coeff.ell
  exact ((Top.c k.q (k.F x)).ℓ.le_of_opNorm_le hl _).trans
    (mul_le_mul_of_nonneg_left hb ((norm_nonneg _).trans hl))

theorem recover (α : Word) :
    let u := k.readout α x
    let r := k.radius α x
    ‖(u.v,u.w)‖ ≤ recovery M P * r ∧ ∀ i, |u.k i| ≤ recovery M P / ε * r := by
  intro u r
  let b := Top.c k.q (k.F x)
  have p := h.transport.coeff
  have hj : 0 < b.J := h.point.valid.self_of_nhds.positive
  have hu : b.J ≤ 1 := h.point.spacing
  have hp := zero_le_one.trans p.one
  have he := h.transport.positive
  have hr : 0 ≤ r := norm_nonneg _
  have hv : ‖b.V‖ ≤ P * ε := p.V.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one he.le h.transport.small (by decide : 2 ≠ 0)) hp)
  have restore {a : ℝ} {v : State} (ha : |a| ≤ P/ε*r) (hv : ‖v‖ ≤ P*ε) :
      ‖a • v‖ ≤ P^2 * r := by
    refine (scale ha hv).trans_eq ?_
    field_simp
    ring
  have hk (i : Axis) : |u.k i| ≤ P/ε*r := by
    have h₀ : |u.k i| = |u.k i / b.J| * b.J := by rw [abs_div,abs_of_pos hj,div_mul_cancel₀ _ hj.ne']
    rw [h₀]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (h.ratio α i)
  have hy (i : Axis) : ‖b.Y u i‖ ≤ (1 + P^2)*r := by
    have hb : ‖Corrected.B b u i‖ ≤ r :=
      (norm_le_pi_norm (k.Y α x) i).trans (norm_snd_le (k.Z α x,k.Y α x))
    have ht := norm_add_le_of_le hb (restore (h.ratio α i) p.R)
    change ‖Corrected.B b u i + (u.k i / b.J) • b.R‖ ≤ _ at ht
    rw [Corrected.B,sub_add_cancel] at ht
    exact ht.trans_eq (by ring)
  have hw (i : Axis) : ‖u.w i‖ ≤ (1 + 2*P^2)*r := by
    have ht := norm_add_le_of_le (hy i) (restore (hk i) hv)
    rw [Column.Coeff.Y,sub_add_cancel] at ht
    exact ht.trans_eq (by ring)
  have hn : ‖b.M u.v‖ ≤ (1+2*P*(1+P^2))*r := by
    have hz : ‖b.Z u‖ ≤ r := norm_fst_le (k.Z α x,k.Y α x)
    have ht := norm_sub_le_of_le hz (pair fun i => act (p.C i) (hy i))
    change ‖b.Z u - ∑ i, b.C i (b.Y u i)‖ ≤ _ at ht
    rw [Column.Coeff.Z,add_sub_cancel_right] at ht
    exact ht.trans_eq (by ring)
  constructor
  · rw [Prod.norm_def,max_le_iff]
    constructor
    · refine (h.point.invert α).trans ((mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg M)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hr
    · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (recovery_nonneg _ _) hr)).mpr
      exact fun i => (hw i).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hr)
  exact fun i => (hk i).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_left _ _) he.le) hr)

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.recover
