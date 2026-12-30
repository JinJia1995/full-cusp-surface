import MHDFourCusp.EntranceCellCoefficients

/-!
# First derivatives of the small plane variables

At the entrance the weak wave and both of its plane derivatives
are bounded by B ε³. Dividing by ε² still sends the value to zero.
This lets us evaluate the smooth residual at a fixed limiting point.
For the state we subtract the rest state before dividing by ε.
The only derivative of J for which we do not divide by ε is J_b.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Sample
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (D HasD)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
variable (c : Sample i ρ L B)

local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => incoming i ρ L B
local notation "X" => PlaneEquations.Point

def W₂ (q : X) := (c.ε^2)⁻¹ • c.weak (c.w.H q)

theorem scaled_weak₂ {a : ℝ} (ha : |a| ≤ B*c.ε^3) :
    ‖(c.ε^2)⁻¹*a‖ ≤ B*c.ε := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos c.pos _)),
    inv_mul_le_iff₀ (pow_pos c.pos _)]
  exact ha.trans_eq (by ring)

theorem tend_W₂ : Tendsto (fun c : Σ₀ => c.W₂ c.v) 𝓕 (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun c => B*c.ε)
  · refine Eventually.of_forall fun c => ?_
    obtain ⟨_,hc⟩ := c.ctrl
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc.cost.le c.pos.le)).mpr
    exact fun j => c.scaled_weak₂ (c.weak_bounds j).1
  simpa using (amplitude (i := i) (L := L) (B := B) (ρ := ρ)).const_mul B

theorem weak_component₂ (j : Family) (a : X) (ha : a = (1,0) ∨ a = (0,1)) :
    Uniform 𝓕 (fun c : Σ₀ => (c.ε^2)⁻¹ * D a (fun q => c.weak q j) (c.w.H c.v)) := by
  apply Uniform.of_le (C := B)
  refine Eventually.of_forall fun c => ?_
  obtain ⟨_,hc⟩ := c.ctrl
  refine (c.scaled_weak₂ ?_).trans (mul_le_of_le_one_right hc.cost.le c.small)
  rcases ha with (rfl|rfl)
  · exact (c.weak_bounds j).2.1
  exact (c.weak_bounds j).2.2

theorem W₂_comp (j : Family) (a : X) :
    D a (fun q => c.W₂ q j) c.v =
      (D a c.w.H c.v).1 * ((c.ε^2)⁻¹ * D (1,0) (fun q => c.weak q j) (c.w.H c.v)) +
      (D a c.w.H c.v).2 * ((c.ε^2)⁻¹ * D (0,1) (fun q => c.weak q j) (c.w.H c.v)) := by
  have hd : DifferentiableAt ℝ (fun q => c.W q j) c.v :=
    (differentiableAt_const c.ε⁻¹).smul
      ((differentiableAt_pi.mp c.weak_diff j).comp c.v (c.smooth c.w.smooth_H))
  have he : (fun q => c.W₂ q j) = fun q => c.ε⁻¹ • c.W q j := by
    funext q
    simp only [W₂,W,Pi.smul_apply,smul_smul,sq,mul_inv]
  rw [he,(scaled_derivative hd _ _).value,c.W_comp j a,smul_eq_mul,← inv_pow]
  ring

theorem along_W₂ (a : X) : Along 𝓕 v a (W₂ (i := i) (ρ := ρ) (L := L) (B := B)) := by
  apply Along.pi
  intro j
  have ht := weak_component₂ (i := i) (ρ := ρ) (L := L) (B := B) j (1,0) (Or.inl rfl)
  have hb := weak_component₂ (i := i) (ρ := ρ) (L := L) (B := B) j (0,1) (Or.inr rfl)
  refine two (f := fun c : Σ₀ => fun x => c.W₂ x j) ?_ ?_ ?_ ?_ a
  · intro c
    exact (differentiableAt_const (c.ε^2)⁻¹).smul ((differentiableAt_pi.mp c.weak_diff j).comp
      c.v (c.smooth c.w.smooth_H))
  · exact (Uniform.tendsto tend_W₂).smaller (Eventually.of_forall fun c => norm_le_pi_norm _ j)
  · apply (ht.sub ((unif_σ.mul inv_mu).mul hb)).congr
    refine Eventually.of_forall fun c => ?_
    dsimp only
    rw [c.W₂_comp,c.tderiv (c.smooth c.w.smooth_H) (c.w.derivative_H c.box)]
    dsimp only
    ring
  · apply (inv_mu.mul hb).congr
    refine Eventually.of_forall fun c => ?_
    have hd : HasDerivAt (fun x => c.w.H (c.v.1,x))
        (0,(c.w.μ (c.w.H c.v))⁻¹) c.v.2 :=
      (hasDerivAt_const c.v.2 c.v.1).prodMk (c.w.label_inverse c.box)
    dsimp only
    rw [c.W₂_comp,c.bderiv (c.smooth c.w.smooth_H) hd]
    simp only [zero_mul,zero_add]

theorem along_scaled₂_V (a : X) :
    Along 𝓕 v a (fun c : Σ₀ => fun y => (c.ε^2)⁻¹ • c.w.V y) := by
  have hg := (along_Z (i := i) (ρ := ρ) (L := L) (B := B) a).prod (along_W₂ a)
  have hh : ContDiffAt ℝ ∞ (regular i (row (slope i))) (rest,0) :=
    regular_smooth rest_oblique (row_ne i rest_oblique.1 (slope_ne i))
  apply (hg.smooth (tend_Z.prodMk_nhds tend_W₂) hh).congr
  refine Eventually.of_forall fun c => Eventually.of_forall fun y => ?_
  dsimp only [W₂,Window.V,weak]
  rw [regular_smul]
  exact congrArg ((c.ε^2)⁻¹ • ·) (regular_scale i _ c.pos.ne' (slope i)).symm

def Z₁ (q : X) := c.ε⁻¹ • (c.w.Z q - rest)

theorem Z₁_D (a : X) : D a c.Z₁ c.v = c.ε⁻¹ • D a c.w.Z c.v := by
  have h := (HasD.eval (c.smooth c.w.smooth_Z) a).sub (HasD.const c.v a rest)
  unfold Z₁
  rw [(scaled_derivative h.diff _ _).value,h.value,sub_zero]

theorem along_Z₁ (a : X) :
    Along 𝓕 v a (Z₁ (i := i) (ρ := ρ) (L := L) (B := B)) := by
  have hn := (along_N (i := i) (ρ := ρ) (L := L) (B := B) a).val
  refine two (f := Z₁) (fun c => (differentiableAt_const c.ε⁻¹).smul
    ((c.smooth c.w.smooth_Z).sub (differentiableAt_const _))) ?_ ?_ ?_ a
  · refine Uniform.of_le (C := L) (Eventually.of_forall fun c => ?_)
    rw [Z₁,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr c.pos),
      inv_mul_le_iff₀ c.pos,mul_comm]
    exact c.accuracy.state
  · have ht := Uniform.tendsto ((smooth_transport i rest_oblique).continuousAt.tendsto.comp
      (tend_Z (i := i) (ρ := ρ) (L := L) (B := B)))
    apply ((ht.apply (along_scaled_V a).val).sub (unif_σ.smul hn)).congr
    refine Eventually.of_forall fun c => ?_
    dsimp only [Function.comp_apply]
    rw [c.Z₁_D,c.tderiv (c.smooth c.w.smooth_Z) (c.w.state_evolution c.box),
      smul_sub,map_smul,c.w.N_eq c.box,smul_comm c.ε⁻¹ (c.w.σ c.v)]
  apply hn.congr
  refine Eventually.of_forall fun c => ?_
  dsimp only
  rw [c.Z₁_D,c.bderiv (c.smooth c.w.smooth_Z) (c.w.numerator c.box)]

theorem unif_time_J :
    Uniform 𝓕 (fun c : Σ₀ => c.ε⁻¹ * D (1,0) c.w.J c.v) := by
  refine Uniform.of_le (C := 3*i.k/2) (Eventually.of_forall fun c => ?_)
  rw [c.tderiv (c.smooth c.w.smooth_J) (c.w.J_time c.box),Real.norm_eq_abs,
    abs_mul,abs_of_pos (inv_pos.mpr c.pos),inv_mul_le_iff₀ c.pos]
  obtain ⟨h₁,h₂⟩ := (c.hg.compression _ c.box.1 _ c.label.le).2
  change c.ε*i.k/2 ≤ -c.w.Jt c.v at h₁
  change -c.w.Jt c.v ≤ 3*c.ε*i.k/2 at h₂
  rw [abs_of_nonpos (by linarith only [h₁,mul_pos c.pos i.k_pos])]
  exact h₂.trans_eq (by ring)

theorem unif_side_J (k : PressureWord.Index) (hk : k ≠ some 0) :
    Uniform 𝓕 (fun c : Σ₀ => c.ε⁻¹ * D (e k) c.J c.p) := by
  have he (c : Σ₀) : D (e k) c.J c.p = D (planeProj (e k)) c.w.J c.v := by
    have hd : DifferentiableAt ℝ c.w.J (planeProj c.p) := by
      rw [proj]
      exact c.smooth c.w.smooth_J
    change fderiv ℝ (c.w.J ∘ planeProj) c.p _ = _
    rw [fderiv_comp c.p hd planeProj.differentiableAt,planeProj.fderiv,
      ContinuousLinearMap.comp_apply,proj]
    rfl
  cases k with
  | none =>
    apply unif_time_J.congr
    exact Eventually.of_forall fun c => by dsimp only; rw [he,planeProj_time]
  | some j =>
    cases j using Fin.cases with
    | zero => exact (hk rfl).elim
    | succ j =>
      apply (Uniform.const 𝓕 (0:ℝ)).congr
      exact Eventually.of_forall fun c => by dsimp only; rw [he,planeProj_trans,D,map_zero,mul_zero]

end MHDFourCusp.Terminal.EntranceCell.Sample
end
