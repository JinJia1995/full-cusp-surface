import MHDFourCusp.TiltedJointCombined
import MHDFourCusp.PressureCollarMass

/-!
# The three normal fluxes on the changing part of the cutoff

The only inverse spacing in the price is one inverse *collar* spacing.
Indeed J Bᵢ is the geometric slope and M Bᵢ = M Yᵢ.  The transported
lower flux contains the square of U, not that of Y.  The correction
to its normal component is retained before applying the metric bound.
-/

set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 3600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set
open PressureEnergy (Box event Coeff Col Graph Fields)
open PressureRows (Axis)
open LowerMaterial
open Recovery.Product
open Geometric (Gₐ Gᵢ Xa)
open StripNorm (topWords)

private theorem face_form {F : LocalEnergy.Form State} {v w : State} {A V W : ℝ}
    (hF : ‖F‖ ≤ A) (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ W) :
    |F v w| ≤ A*V*W := by
  rw [← Real.norm_eq_abs]
  exact apply_le (apply_le hF hv) hw

private theorem face_mul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x*y| ≤ X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem face_add {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x+y| ≤ X+Y := (abs_add_le _ _).trans (add_le_add hx hy)

private theorem face_axes {f : Axis → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ 2*C :=
  (Finset.abs_sum_le_sum_abs _ _).trans (axis_two h)

private theorem face_scaled {ε : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1) (w : Q) :
    ‖SmallDensity.scaled ε w‖ ≤ ‖w‖ := by
  have h : ‖ε • w.2.1‖ ≤ ‖w.2.1‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
    exact mul_le_of_le_one_left (norm_nonneg _) he₁
  change max ‖w.1‖ (max ‖ε • w.2.1‖ ‖w.2.2‖) ≤
    max ‖w.1‖ (max ‖w.2.1‖ ‖w.2.2‖)
  exact max_le_max le_rfl (max_le_max h le_rfl)

/-- Price of the actual lower normal flux for a collar jet of size H. -/
def lowFacePrice (A P B H : ℝ) :=
  let Z := zCost P * H
  let V := P * Z
  let T := Z + V
  let U := uCost P * H
  B * ((P*(A*T*Z) + A*T*V) + (7/9:ℝ)*(A*V*V) + P*(2*(A*U*U)))

def highFacePrice (A P B H j : ℝ) :=
  let Z := zCost P * H
  let Y := yCost P * H
  let R := Y + (H/j)*P
  B * ((P*(A*Z*Z) + A*Z*(P*Z)) + 2*(P*(A*R*(Y+H*P)) + A*R*(P*Y)))

def geomFacePrice (M A P B H : ℝ) :=
  let X := H + 2*(H * Real.sqrt M)
  let Y := yCost P * H
  let price := fun W => P*(A*(W+H*P)*(W+H*P)) + A*W*(P*W)
  B * (price X + 2*price Y)

variable {k : Cut} {x : Point} {m ε M L c P A B K C H j : ℝ} {α : Word}

/-- The old Y-square cancels algebraically, including its lapse factor. -/
theorem lowFlux_normal (k : Cut) (x : Point) (α : Word)
    (hu : k.q.U (k.F x) ∈ Ω) :
    let f := k.G.fields
    let p := k.F x
    let Z := k.G.Z (k.W α) p
    let V := f.M p Z
    let T := f.test p Z
    let R := Ring.inverse (f.lowerClockMatrix p (k.a x))
    let S := square (f.A ∘ k.F) (U k.G (k.W α) k.t k.d₀ k.g) x
    k.lowFlux α .a x = k.g x *
      ((f.J p*f.σ p*f.A p T Z + f.A p T V) -
        f.m p * f.A p V (f.lowerSideMatrix p (k.a x) (R V)) + f.J p*f.σ p*S) := by
  intro f p Z V T R S
  let Y := k.G.squareY (k.W α) p
  change k.g x * (f.flux .a p Z Z + (f.J p*f.σ p)*Y) -
    k.g x*f.m p*f.A p V (f.lowerSideMatrix p (k.a x) (R V)) +
    (k.g x*(f.J p*f.σ p))*(S-Y) = _
  have hp : f.U p ∈ Ω := hu
  rw [f.flux_a hp]
  unfold T V
  ring

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

private theorem face_columns (hw : ‖pulledStateJet k.q k.F α x‖ ≤ H) :
    let p := k.F x
    let W := k.W α p
    ‖k.G.Z (k.W α) p‖ ≤ zCost P * H ∧
    (∀ i, ‖k.G.Y (k.W α) i p‖ ≤ yCost P * H) ∧
    (∀ i, ‖U k.G (k.W α) k.t k.d₀ k.g i x‖ ≤ uCost P * H) ∧
    |W.j| ≤ H ∧ (∀ i, |W.k i| ≤ H) ∧ ‖W.v‖ ≤ H := by
  intro p W
  let d := h.transport
  let w := pulledStateJet k.q k.F α x
  have hP := zero_le_one.trans d.coeff.one
  have he : W = StripNorm.column w :=
    entranceWordColumn_at k.q k.t k.d₀ k.g α x d.tm d.inv
  have hz : ColumnBounds k.G p W P ε ‖SmallDensity.scaled ε w‖ := by
    rw [he]
    exact column_bounds k.q k.cut k.ν p d.positive.le d.small d.coeff w
  have hs := (face_scaled d.positive.le d.small w).trans hw
  refine ⟨hz.Z.trans (mul_le_mul_of_nonneg_left hs (by unfold zCost yCost; positivity)),
    fun i => (hz.Y i).trans (mul_le_mul_of_nonneg_left hs (by unfold yCost; positivity)),
    fun i => (U_norm k.q k.t k.d₀ k.g k.cut k.ν x (k.W α) i d.positive d.coeff
      d.drift d.slope hz).trans (mul_le_mul_of_nonneg_left hs
        (by unfold uCost pCost zCost yCost; positivity)),?_⟩
  have hb : ‖w.2.1‖ ≤ H := (norm_fst_le w.2).trans ((norm_snd_le w).trans hw)
  rw [he]
  refine ⟨?_,fun i => ?_,(norm_fst_le w.2.2).trans
    ((norm_snd_le w.2).trans ((norm_snd_le w).trans hw))⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_fst_le w.2.1).trans hb
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w.2.1.2 i).trans ((norm_snd_le w.2.1).trans hb)

theorem low_face (hw : ‖pulledStateJet k.q k.F α x‖ ≤ H) :
    |k.lowFlux α .a x| ≤ lowFacePrice A P B H := by
  let p := k.F x
  let f := k.G.fields
  let Z := k.G.Z (k.W α) p
  let V := f.M p Z
  let T := f.test p Z
  let R := Ring.inverse (f.lowerClockMatrix p (k.a x))
  let d := h.transport
  have hu : f.U p ∈ Ω := d.frame.state
  have hA : ‖f.A p‖ ≤ A := d.metric
  have hJ : |f.J p| ≤ 1 := (abs_of_nonneg (d.weight.le.trans d.spacing)).le.trans d.upper
  have hσ : |f.J p * f.σ p| ≤ P :=
    (face_mul hJ (sigma_le d.small d.coeff)).trans_eq (one_mul _)
  obtain ⟨hz,_,hu',_⟩ := h.face_columns hw
  have hv : ‖V‖ ≤ P * (zCost P * H) := apply_le d.coeff.M hz
  have ht : ‖T‖ ≤ zCost P * H + P * (zCost P * H) := by
    change ‖Z - f.m p • V‖ ≤ _
    exact norm_sub_le_of_le hz ((scalar_le h.amplitude hv).trans_eq (one_mul _))
  have hi := f.lowerSide_inverse_diagonal_abs p (k.a x) hu h.speed d.slope R
    (fun v => (f.lowerClockMatrix_ringInverse p (k.a x) hu h.speed d.slope v).2) V
  have hc := hi.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (face_form hA hv hv)) (by norm_num))
  have hc' := (face_mul h.amplitude hc).trans_eq (one_mul _)
  rw [lowFlux_normal k x α hu]
  refine face_mul d.bound.lapse (face_add ((abs_sub _ _).trans (add_le_add
    (face_add (face_mul hσ (face_form hA ht hz)) (face_form hA ht hv)) hc')) ?_)
  exact face_mul hσ (face_axes fun i => face_form hA (hu' i) (hu' i))

/-- No factor j⁻¹ is hidden in the normalized slope bound. -/
private theorem face_Ri (i : Axis) :
    ‖(Top.c k.q (k.F x)).Ri i‖ ≤ Real.sqrt M := by
  obtain ⟨e,V,heq,hT,hz⟩ := h.test
  let z := LowerMatrix.normalized ε (state k.q (k.F x))
  let D := (symbols e).coeff z
  have hsq : ‖D.Ri i‖^2 ≤ M :=
    (Finset.single_le_sum (f:=fun j => ‖D.Ri j‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (hT.slopes _ hz)
  rw [SmallDensity.chart_coeff h.transport.positive.ne' heq (hT.regular _ hz)]
  change ‖ε • D.Ri i‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.transport.positive]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.transport.small).trans
    (Real.le_sqrt_of_sq_le hsq)

end Core

/-- Keeping the J on the second corrected column saves one inverse
power of the collar spacing in the signed top flux. -/
private theorem face_B {b : Coeff} {F : LocalEnergy.Form State} {W : Col}
    {i : Axis} {Y : ℝ} (hJ : 0 < b.J) (hj : 0 < j) (hfloor : j ≤ b.J)
    (hF : ‖F‖ ≤ A) (hs : |b.σ| ≤ P) (hM : ‖b.M‖ ≤ P)
    (hR : ‖b.R‖ ≤ P) (hkern : b.M b.R = 0)
    (hy : ‖b.Y W i‖ ≤ Y) (hk : |W.k i| ≤ H) (hJ₁ : b.J ≤ 1) :
    let Z := Corrected.B b W i
    let R := Y + (H/j)*P
    |ColumnFlux.matrix b F .a Z Z| ≤ P*(A*R*(Y+H*P)) + A*R*(P*Y) := by
  intro Z R
  have hratio : |W.k i / b.J| ≤ H/j := by
    rw [abs_div,abs_of_pos hJ]
    exact div_le_div₀ ((abs_nonneg _).trans hk) hk hj hfloor
  have hz : ‖Z‖ ≤ R := norm_sub_le_of_le hy (scalar_le hratio hR)
  have hzj : ‖b.J • Z‖ ≤ Y+H*P := by
    unfold Z Corrected.B
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ hJ.ne']
    exact norm_sub_le_of_le
      ((scalar_le ((abs_of_pos hJ).le.trans hJ₁) hy).trans_eq (one_mul _)) (scalar_le hk hR)
  have hzm : ‖b.M Z‖ ≤ P*Y := by
    unfold Z Corrected.B
    rw [map_sub,map_smul,hkern,smul_zero,sub_zero]
    exact apply_le hM hy
  rw [ColumnFlux.matrix_normal,mul_comm b.J,mul_assoc,← smul_eq_mul b.J,← map_smul]
  exact face_add (face_mul hs (face_form hF hz hzj)) (face_form hF hz hzm)

private theorem face_geo {b : Coeff} {F : LocalEnergy.Form State}
    {w : State} {u W : ℝ} (hJ : |b.J| ≤ 1) (hF : ‖F‖ ≤ A)
    (hs : |b.σ| ≤ P) (hM : ‖b.M‖ ≤ P) (hR : ‖b.R‖ ≤ P)
    (hw : ‖w‖ ≤ W) (hu : |u| ≤ H) :
    |GeoFlux.component b F (Cusp.Flux.geometric b.R w b.J u) w .a| ≤
      P*(A*(W+H*P)*(W+H*P)) + A*W*(P*W) := by
  have hG : ‖Cusp.Flux.geometric b.R w b.J u‖ ≤ W+H*P :=
    norm_sub_le_of_le ((scalar_le hJ hw).trans_eq (one_mul _)) (scalar_le hu hR)
  refine face_add (face_mul hs (face_form hF hG hG)) ?_
  exact (face_mul hJ (face_form hF hw (apply_le hM hw))).trans_eq (one_mul _)

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem high_face (hj : 0 < j) (hfloor : j ≤ k.q.J (k.F x))
    (hw : ‖pulledStateJet k.q k.F α x‖ ≤ H) :
    |k.highFlux α .a x| ≤ highFacePrice A P B H j := by
  let p := k.F x
  let b := Top.c k.q p
  let W := k.W α p
  let F := Top.A k.q p
  let d := h.transport
  have hJ : 0 < b.J := d.weight.trans_le d.spacing
  have hJ₁ : b.J ≤ 1 := d.upper
  have hA : ‖F‖ ≤ A := d.metric
  have hσ : |b.σ| ≤ P := sigma_le d.small d.coeff
  have hR : ‖b.R‖ ≤ P := d.coeff.R.trans
    (mul_le_of_le_one_right (zero_le_one.trans d.coeff.one) d.small)
  have hM : ‖b.M‖ ≤ P := d.coeff.M
  have hkern : b.M b.R = 0 := d.valid.self_of_nhds.base.eigen
  obtain ⟨hz,hy,_,_,hk,_⟩ := h.face_columns hw
  change |k.g x * (ColumnFlux.matrix b F .a (b.Z W) (b.Z W) +
    ∑ i, ColumnFlux.matrix b F .a (Corrected.B b W i) (Corrected.B b W i))| ≤ _
  refine face_mul d.bound.lapse (face_add ?_ (face_axes fun i =>
    face_B (W:=W) (i:=i) hJ hj hfloor hA hσ hM hR hkern (hy i) (hk i) hJ₁))
  rw [ColumnFlux.matrix_normal]
  have hjs := (face_mul ((abs_of_pos hJ).le.trans hJ₁) hσ).trans_eq (one_mul _)
  exact face_add (face_mul hjs (face_form hA hz hz)) (face_form hA hz (apply_le hM hz))

theorem geom_face (hw : ‖pulledStateJet k.q k.F α x‖ ≤ H) :
    |k.auxFlux α .a x| ≤ geomFacePrice M A P B H := by
  let p := k.F x
  let b := Top.c k.q p
  let W := k.W α p
  let F := Top.A k.q p
  let d := h.transport
  have hJ : |b.J| ≤ 1 := (abs_of_nonneg (d.weight.le.trans d.spacing)).le.trans d.upper
  have hA : ‖F‖ ≤ A := d.metric
  have hσ : |b.σ| ≤ P := sigma_le d.small d.coeff
  have hR : ‖b.R‖ ≤ P := d.coeff.R.trans
    (mul_le_of_le_one_right (zero_le_one.trans d.coeff.one) d.small)
  have hM : ‖b.M‖ ≤ P := d.coeff.M
  obtain ⟨_,hy,_,hj,hk,hv⟩ := h.face_columns hw
  have hX : ‖Xa b W‖ ≤ H + 2*(H * Real.sqrt M) :=
    norm_add_le_of_le ((scalar_le hJ hv).trans_eq (one_mul _))
      ((norm_sum_le _ _).trans (axis_two fun i => scalar_le (hk i) (h.face_Ri i)))
  change |k.g x * (GeoFlux.component b F (Gₐ b W) (Xa b W) .a +
    ∑ i, GeoFlux.component b F (Gᵢ b W i) (b.Y W i) .a)| ≤ _
  exact face_mul d.bound.lapse (face_add (face_geo hJ hA hσ hM hR hX hj)
    (face_axes fun i => face_geo hJ hA hσ hM hR (hy i) (hk i)))

end Core

private def faceTotal (nL nT nG : ℕ) (V M A P B H j : ℝ) :=
  (nL : ℝ) * (V * lowFacePrice A P B H) +
  (nT : ℝ) * (V * highFacePrice A P B H j) +
  (nG : ℝ) * (V * geomFacePrice M A P B H)

/-- The order and a common variation bound can be chosen before ε. -/
def faceEnvelope (N : ℕ) (V M A P B H j : ℝ) :=
  faceTotal (Hierarchy.lower N).card (topWords Index N).card (Hierarchy.positive N).card
    V M A P B H j

/-- Unlike a supremum of the cutoff derivative, the variation
allows one to shrink the transition layer without a width loss. -/
def facePrice (b : Box) (N : ℕ) (M A P B H j : ℝ) :=
  faceEnvelope N (Hierarchy.cutVariation b) M A P B H j

private theorem high_face_scaled {A P B H η ε : ℝ}
    (ha : 0 ≤ A) (hp : 0 ≤ P) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hη : 0 < η) (he : 0 < ε) (he₁ : ε ≤ 1) :
    highFacePrice A P B H (η*ε^4) * ε^4 ≤ highFacePrice A P B H η := by
  let Y := yCost P * H
  let Z := zCost P * H
  let E := P*(A*Z*Z) + A*Z*(P*Z)
  let F := 2*(P*A*(Y+H*P) + A*(P*Y))
  have hy : 0 ≤ Y := by unfold Y yCost; positivity
  have hz : 0 ≤ Z := by unfold Z zCost yCost; positivity
  have ht : ε^4 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ he.le he₁ 4
  have hR : (Y + H/(η*ε^4)*P)*ε^4 ≤ Y + H/η*P := by
    have hcancel : H/(η*ε^4)*P*ε^4 = H/η*P := by field_simp; ring
    rw [add_mul, hcancel]
    exact add_le_add (mul_le_of_le_one_right hy ht) le_rfl
  have heq (r : ℝ) : highFacePrice A P B H r = B*(E + F*(Y + H/r*P)) := by
    unfold highFacePrice E F Y Z
    ring
  rw [heq,heq,mul_assoc B,add_mul,mul_assoc F]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_right (by unfold E; positivity) ht)
       (mul_le_mul_of_nonneg_left hR (by unfold F; positivity))) hb

private theorem faceTotal_scaled (nL nT nG : ℕ) (M : ℝ)
    {V V₀ A P B H η ε : ℝ} (hv : 0 ≤ V) (hv₀ : V ≤ V₀)
    (ha : 0 ≤ A) (hp : 0 ≤ P) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hη : 0 < η) (he : 0 < ε) (he₁ : ε ≤ 1) :
    faceTotal nL nT nG V M A P B H (η*ε^4) * ε^4 ≤
      faceTotal nL nT nG V₀ M A P B H η := by
  have hpow : ε^4 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ he.le he₁ 4
  have hlow : 0 ≤ lowFacePrice A P B H := by
    dsimp [lowFacePrice,uCost,pCost,zCost,yCost]; positivity
  have hgeo : 0 ≤ geomFacePrice M A P B H := by
    dsimp [geomFacePrice,yCost]; positivity
  have htop : 0 ≤ highFacePrice A P B H η := by
    dsimp [highFacePrice,zCost,yCost]; positivity
  have transfer (n : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hs : a * ε^4 ≤ b) :
      ((n:ℝ)*(V*a))*ε^4 ≤ (n:ℝ)*(V₀*b) := by
    rw [mul_assoc, mul_assoc V]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hs hv).trans
         (mul_le_mul_of_nonneg_right hv₀ hb)) (Nat.cast_nonneg _)
  unfold faceTotal
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (transfer _ hlow (mul_le_of_le_one_right hlow hpow))
    (transfer _ htop (high_face_scaled ha hp hb hh hη he he₁)))
    (transfer _ hgeo (mul_le_of_le_one_right hgeo hpow))

/-- A collar spacing of η ε⁴ loses at most four powers, not eight.
The right hand side is independent of both the box and the amplitude. -/
theorem facePrice_scaled {b : Box} (N : ℕ) (M : ℝ) {V η : ℝ}
    (hv : Hierarchy.cutVariation b ≤ V)
    (ha : 0 ≤ A) (hp : 0 ≤ P) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hη : 0 < η) (he : 0 < ε) (he₁ : ε ≤ 1) :
    facePrice b N M A P B H (η*ε^4) * ε^4 ≤ faceEnvelope N V M A P B H η :=
  faceTotal_scaled _ _ _ M (Hierarchy.cutVariation_nonneg b) hv ha hp hb hh hη he he₁

private theorem face_bound {b : Box} {r s W : ℝ} {I : Finset Word}
    {F : Word → PressureEnergy.Flux} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hf : ∀ α ∈ I, ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 →
      |F α .a (event s z)| ≤ W) :
    |face b I F r s| ≤ (I.card : ℝ) * (Hierarchy.cutVariation b * W) := by
  unfold face
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun α hα => ?_
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hr _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one hr hr₁ (mul_nonneg (by norm_num) (power_nonneg α)))).trans
      (Hierarchy.collar_integral (hf α hα))

/-- The slope has opposite signs at the two ends. This estimate for
the absolute value of the signed integral controls both, without any
restriction on the signs of the speeds. The entrance jets are needed
only where the cutoff changes. -/
theorem faces_bound {b : Box} {μ : ℝ → ℝ} {s c₀ : ℝ}
    (hc : Time.Clock μ b.start b.stop c₀)
    (hp : b.On (fun x => k.Core x (μ (x none)) ε M L c P A B K C))
    (hj : 0 < j) (hs : s ∈ Icc b.start b.stop)
    (hcollar : ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 →
      let x := event s z
      j ≤ k.q.J (k.F x) ∧ ∀ α ∈ Hierarchy.positive k.N,
        ‖pulledStateJet k.q k.F α x‖ ≤ H) :
    |k.faces b (μ s) s| ≤ facePrice b k.N M A P B H j := by
  have hr := (hc.pos s hs).le
  have hr₁ := Cusp.Hierarchy.clock_le_one hc hs
  unfold faces facePrice faceEnvelope faceTotal
  refine face_add (face_add (face_bound hr hr₁ ?_) (face_bound hr hr₁ ?_))
    (face_bound hr hr₁ ?_)
  · intro α hα z hz hn
    exact (hp s hs z hz).low_face ((hcollar z hz hn).2 α (Finset.mem_union_left _ hα))
  · intro α hα z hz hn
    obtain ⟨hfloor,hw⟩ := hcollar z hz hn
    exact (hp s hs z hz).high_face hj hfloor (hw α (Finset.mem_union_right _ hα))
  · intro α hα z hz hn
    exact (hp s hs z hz).geom_face ((hcollar z hz hn).2 α hα)

/-- One and the same nonnegative rate is admissible for every prefix
and obeys the scaled budget required by the clock-duration estimate. -/
theorem faces_prefix {b : Box} {μ : ℝ → ℝ} {c₀ η V : ℝ}
    (hc : Time.Clock μ b.start b.stop c₀)
    (hp : b.On (fun x => k.Core x (μ (x none)) ε M L c P A B K C))
    (hh : 0 ≤ H) (hη : 0 < η) (hv : Hierarchy.cutVariation b ≤ V)
    (hcollar : ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 →
      let x := event s z
      η*ε^4 ≤ k.q.J (k.F x) ∧ ∀ α ∈ Hierarchy.positive k.N,
        ‖pulledStateJet k.q k.F α x‖ ≤ H) :
    let Λ := facePrice b k.N M A P B H (η*ε^4)
    0 ≤ Λ ∧ Λ*ε^4 ≤ faceEnvelope k.N V M A P B H η ∧
      ∀ s ∈ Ico b.start b.stop, k.faces b (μ s) s ≤ Λ := by
  intro Λ
  have hs := left_mem_Icc.mpr b.time
  have d := (hp _ hs _ (left_mem_Icc.mpr b.sides)).transport
  have hj : 0 < η*ε^4 := mul_pos hη (pow_pos d.positive _)
  have hbound (s : ℝ) (ht : s ∈ Icc b.start b.stop) : |k.faces b (μ s) s| ≤ Λ :=
    faces_bound hc hp hj ht (hcollar s ht)
  exact ⟨(abs_nonneg _).trans (hbound _ hs),
    facePrice_scaled k.N M hv
      ((norm_nonneg ((base k.q).fields.A (k.F (event b.start b.lo)))).trans d.metric)
      (zero_le_one.trans d.coeff.one)
      d.bound.nonneg hh hη d.positive d.small,
    fun s ht => (le_abs_self _).trans (hbound s (Ico_subset_Icc_self ht))⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
