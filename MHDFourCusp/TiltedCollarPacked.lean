import MHDFourCusp.TiltedCollarSlope
import MHDFourCusp.CollarPressureWords

/-!
# Rough estimates of the packed state on the shrinking side strip

The physical estimates lose eight powers per derivative. In the zoom
by seventeen powers the inverse and the graph slopes are bounded.
The state as a whole costs only eight powers, including V: the
normal pressure derivative and the right eigenvector use opposite units.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open PressureRows (D Chart Eigen Args db dy label)
open Ordinary (Bound SmoothJetBound physicalPacked physicalPacked_germ)
open scoped ContDiff

variable {S E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : S → Chart} {z : S → Point} {ε : S → ℝ}
  {N : ℕ} {B : ℝ} {e : Eigen} {K : Set Args}

theorem Scaled.smooth {X : S → Point} {A R : S → ℝ} {F : S → Point → E}
    (h : Scaled X A R N F) (p : S) (ha : A p ≠ 0) (hr : R p ≠ 0) :
    ContDiffAt ℝ ∞ (F p) (X p) := by
  let T := fun y : Point => (R p)⁻¹ • (y-X p)
  have st : ContDiff ℝ ∞ T :=
    contDiff_const.smul (contDiff_id.sub contDiff_const)
  have e₀ : T (X p) = 0 := by simp [T]
  have sm := h.1 p
  rw [← e₀] at sm
  have eq : F p = fun y => (A p)⁻¹ • (A p • F p (zoom (X p) (R p) (T y))) := by
    funext y
    simp [T,zoom,inv_smul_smul₀ ha,smul_inv_smul₀ hr]
  rw [eq]
  exact contDiffAt_const.smul (sm.comp _ st.contDiffAt)

private theorem weight {v : E} {a : ℝ} {l m : ℕ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hl : l ≤ m) (h : ‖v‖ ≤ B/a^l) : ‖(a^m) • v‖ ≤ B := by
  have he := ha.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le ha.2 hl)
    (norm_nonneg _)).trans ((le_div_iff₀ (by positivity)).mp h)

namespace Micro
variable (h : Micro g z ε e N B)
include h

theorem amp (n : ℕ) : SmoothJetBound (fun _ : S => (0:Point)) N (fun p _ => ε p^n) :=
  Ordinary.SmoothJetBound.const_family ⟨1,zero_le_one,fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (h.size p).1.le _)]
    exact pow_le_one₀ (h.size p).1.le (h.size p).2⟩

theorem field_zoom : SmoothJetBound (fun _ : S => (0:Point)) N
    (fun p y => (g p).u (ray g z ε p y)) := by
  have sm : Scaled (fun p => (g p).graph (z p)) (fun _ => 1) (fun p => ε p^17) N
      (fun p => (g p).u) := by
    apply scaled_of_words (fun p => (h.regular p).physical)
    intro α ha
    refine ⟨B,h.cost,fun p => ?_⟩
    dsimp only
    rw [one_mul,← pow_mul]
    exact weight (h.size p) (by omega : 8*α.length ≤ 17*α.length) (h.physical p α (by omega))
  simpa only [Scaled,one_smul,ray] using sm

theorem grad_zoom (i : Index) : SmoothJetBound (fun _ : S => (0:Point)) N
    (fun p y => (ε p)^8 • step i (g p).u (ray g z ε p y)) := by
  change Scaled (fun p => (g p).graph (z p)) (fun p => ε p^8) (fun p => ε p^17) N
    (fun p => step i (g p).u)
  apply scaled_of_words (fun p => step_smooth (h.regular p).physical i)
  intro α ha
  refine ⟨B,h.cost,fun p => ?_⟩
  have b := h.physical p (i::α) (by simpa using ha)
  rw [List.length_cons,jet_cons] at b
  dsimp only
  rw [← pow_mul,← pow_add]
  exact weight (h.size p) (by omega : 8*(α.length+1) ≤ 8+17*α.length) b

theorem reciprocal : SmoothJetBound (fun _ : S => (0:Point)) N
    (fun p y => ((g p).normalLabel (ray g z ε p y))⁻¹) := by
  apply (h.inverse.smul h.J_const).germ
  intro p
  filter_upwards [] with y
  rw [smul_eq_mul,mul_inv]
  have hj := (h.regular p).valid.positive.ne'
  rw [mul_comm _ ((g p).normalLabel _)⁻¹,mul_assoc,inv_mul_cancel₀ hj,mul_one]

private theorem velocity (p : S) (x : Point) (k : PressureRows.Slopes) :
    (ε p)^8 • (D db (g p).u x - (g p).normalLabel x • (g p).e.vector ((g p).u x,k)) =
    (ε p)^8 • D db (g p).u x -
      e.ℓ ((ε p)^8 • D db (g p).u x) • e.vector ((g p).u x,k) := by
  rw [smul_sub,Chart.normalLabel,h.row p,map_smul]
  change _ - (ε p)^8 • (((ε p)⁻¹ * e.ℓ (D db (g p).u x)) •
    (ε p • e.vector ((g p).u x,k))) = _ - _
  rw [smul_smul _ (ε p),mul_comm (ε p)⁻¹, mul_assoc _ (ε p)⁻¹,inv_mul_cancel₀ (h.size p).1.ne',
    mul_one,smul_smul,smul_eq_mul]

theorem packed_zoom (hK : IsCompact K) (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (harg : ∀ p, (g p).args (z p) ∈ K) :
    Scaled (fun p => (g p).graph (z p)) (fun p => ε p^8) (fun p => ε p^17) N
      (fun p => physicalPacked (g p)) := by
  let x := ray g z ε
  let Kf := fun p y i => (g p).graphSlope (dy i) (x p y)
  have hKf : SmoothJetBound (fun _ : S => (0:Point)) N Kf :=
    Ordinary.SmoothJetBound.pi (fun i => h.slopes (some i.succ))
  have eq (p : S) : ((g p).u (x p 0),Kf p 0) = (g p).args (z p) := by
    simp only [Kf,x,ray,zoom_zero]
    congr 1
    funext i
    change (g p).graphSlope (dy i) ((g p).graph (z p)) = (g p).K i (z p)
    rw [Chart.graphSlope_eq (h.regular p).valid,PressureRows.label_y,sub_zero]
    rfl
  have right : SmoothJetBound (fun _ : S => (0:Point)) N
      (fun p y => e.vector ((g p).u (x p y), Kf p y)) :=
    (h.field_zoom.prod hKf).comp hK (fun p => (eq p).symm ▸ harg p) he
  have grad := h.grad_zoom (some 0)
  have v := grad.sub ((grad.linear e.ℓ).smul right)
  have w := Ordinary.SmoothJetBound.pi (fun i : Fin 2 =>
    (h.grad_zoom (some i.succ)).add ((h.slopes (some i.succ)).smul grad))
  have a := h.amp 8
  apply ((a.smul h.field_zoom).prod ((a.smul (h.reciprocal.prod hKf)).prod (v.prod w))).germ
  intro p
  filter_upwards [] with y
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (h.velocity p (x p y) (Kf p y)) ?_))
  funext i
  change ε p^8 • (D (dy i) (g p).u (x p y) + Kf p y i • D db (g p).u (x p y)) = _
  rw [smul_add,smul_comm (ε p^8) (Kf p y i)]
  rfl

theorem packed_word (hK : IsCompact K) (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (harg : ∀ p, (g p).args (z p) ∈ K) (α : Word) (ha : α.length ≤ N) :
    Bound (fun p => (ε p^8 * (ε p^17)^α.length) • jet α (state (g p)) (z p)) := by
  have b := h.packed_zoom hK he harg
  refine (scaled_composition b (fun p => b.smooth p
    (pow_ne_zero _ (h.size p).1.ne') (pow_ne_zero _ (h.size p).1.ne')) h.slopes h.regular α ha).congr ?_
  intro p
  rw [(jet_congr (physicalPacked_germ (h.regular p)) α).eq_of_nhds]

end Micro
end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Micro.packed_word
