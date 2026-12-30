import MHDFourCusp.EntranceCellPlane

/-!
# Differentiating the regular plane residual

On the plane the residual is a smooth function of the state and
the four weak amplitudes. The incoming bounds on those amplitudes
hold for both the time and the label derivative. Dividing by ε
still leaves a bounded first derivative.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db dy HasD)
open MHD.CartesianEnergy (perturbedProblem)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
open MHD.PressureRows (D)
namespace Sample
variable (c : Sample i ρ L B)

local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => incoming i ρ L B
local notation "X" => PlaneEquations.Point

def weak (q : X) := c.w.ch.weakWave q
def W (q : X) := c.ε⁻¹ • c.weak (c.w.H q)

theorem weak_bounds (j : Family) :
    let z := c.w.H c.v
    |c.weak z j| ≤ B*c.ε^3 ∧
    |D (1,0) (fun y => c.weak y j) z| ≤ B*c.ε^3 ∧
    |D (0,1) (fun y => c.weak y j) z| ≤ B*c.ε^3 := by
  intro z
  obtain ⟨K,hK⟩ := c.ctrl
  have ht := c.w.earlier c.box c.interior_time.2
  have hb := bounds_on_past c.h.ready hK ht (.weak j)
  have he : (fun y => c.weak y j) =ᶠ[𝓝 z]
      PlaneEquations.weak i c.U (PlaneRays.X c.U i) j := by
    have hp : past c.start (c.τ i) (c.a i) ∈ 𝓝 z :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ht
    filter_upwards [hp] with y hy
    exact congrFun (c.w.ch.other.eq hy) j
  refine ⟨he.eq_of_nhds ▸ ?_,?_,?_⟩
  · exact hb 0 0 (by decide)
  · rw [D,he.fderiv_eq (𝕜 := ℝ)]
    exact hb 0 1 (by decide)
  rw [D,he.fderiv_eq (𝕜 := ℝ)]
  exact hb 1 0 (by decide)

theorem weak_diff : DifferentiableAt ℝ c.weak (c.w.H c.v) := by
  have ht := c.w.earlier c.box c.interior_time.2
  exact (c.w.ch.other.smooth.differentiableOn (by simp) _ (c.w.maps c.box)).differentiableAt
    (prod_mem_nhds (Ioc_mem_nhds ht.1.1 ht.1.2) (isOpen_Ioo.mem_nhds ht.2))

theorem scaled_weak {a : ℝ} (ha : |a| ≤ B*c.ε^3) : ‖c.ε⁻¹*a‖ ≤ B*c.ε^2 := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr c.pos)]
  exact (mul_le_mul_of_nonneg_left ha (inv_pos.mpr c.pos).le).trans_eq
    (by field_simp [c.pos.ne']; ring)

theorem tend_W : Tendsto (fun c : Σ₀ => c.W c.v) 𝓕 (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun c => B*c.ε^2)
  · refine Eventually.of_forall fun c => ?_
    obtain ⟨_,hc⟩ := c.ctrl
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc.cost.le (sq_nonneg _))).mpr
    intro j
    exact c.scaled_weak (c.weak_bounds j).1
  simpa using (tends_pow (i := i) (L := L) (B := B) (ρ := ρ) (n := 2) (by decide)).const_mul B

theorem weak_component (j : Family) (a : X)
    (ha : a = (1,0) ∨ a = (0,1)) :
    Uniform 𝓕 (fun c : Σ₀ => c.ε⁻¹ * D a (fun q => c.weak q j) (c.w.H c.v)) := by
  apply Uniform.of_le (C := B)
  refine Eventually.of_forall fun c => ?_
  obtain ⟨_,hc⟩ := c.ctrl
  refine (c.scaled_weak ?_).trans (mul_le_of_le_one_right hc.cost.le
    (pow_le_one₀ c.pos.le c.small))
  rcases ha with (rfl|rfl)
  · exact (c.weak_bounds j).2.1
  exact (c.weak_bounds j).2.2

theorem inv_mu : Uniform 𝓕 (fun c : Σ₀ => (c.w.μ (c.w.H c.v))⁻¹) := by
  refine Uniform.of_le (C := 2) (Eventually.of_forall fun c => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (c.w.μ_pos c.box)),
    inv_le_iff_one_le_mul₀ (c.w.μ_pos c.box)]
  linarith only [(c.w.μ_bounds c.box).1]

theorem W_comp (j : Family) (a : X) :
    D a (fun q => c.W q j) c.v =
      (D a c.w.H c.v).1 * (c.ε⁻¹ * D (1,0) (fun q => c.weak q j) (c.w.H c.v)) +
      (D a c.w.H c.v).2 * (c.ε⁻¹ * D (0,1) (fun q => c.weak q j) (c.w.H c.v)) := by
  have hd := (differentiableAt_pi.mp c.weak_diff j)
  have hh := c.smooth c.w.smooth_H
  have hc := (HasD.eval hd _).comp (HasD.eval hh a)
  change D a (fun y => c.ε⁻¹ • (c.weak (c.w.H y) j)) c.v = _
  rw [(scaled_derivative hc.diff _ _).value,hc.value]
  let v := D a c.w.H c.v
  have he : v = v.1 • ((1,0):X) + v.2 • ((0,1):X) := by ext <;> simp
  change c.ε⁻¹ • fderiv ℝ (fun q => c.weak q j) (c.w.H c.v) v = _
  conv_lhs => rw [he]
  simp only [map_add,map_smul,smul_eq_mul,D,v]
  ring

theorem along_W (a : X) : Along 𝓕 v a (W (i := i) (ρ := ρ) (L := L) (B := B)) := by
  apply Along.pi
  intro j
  have ht := weak_component (i := i) (ρ := ρ) (L := L) (B := B) j (1,0) (Or.inl rfl)
  have hb := weak_component (i := i) (ρ := ρ) (L := L) (B := B) j (0,1) (Or.inr rfl)
  refine two (f := fun c : Σ₀ => fun x => c.W x j) ?_ ?_ ?_ ?_ a
  · intro c
    exact (differentiableAt_const c.ε⁻¹).smul ((differentiableAt_pi.mp c.weak_diff j).comp
      c.v (c.smooth c.w.smooth_H))
  · exact (Uniform.tendsto tend_W).smaller (Eventually.of_forall fun c => norm_le_pi_norm _ j)
  · apply (ht.sub ((unif_σ.mul inv_mu).mul hb)).congr
    refine Eventually.of_forall fun c => ?_
    dsimp only
    rw [c.W_comp,c.tderiv (c.smooth c.w.smooth_H) (c.w.derivative_H c.box)]
    dsimp only
    ring
  · apply (inv_mu.mul hb).congr
    refine Eventually.of_forall fun c => ?_
    have hd : HasDerivAt (fun x => c.w.H (c.v.1,x))
        (0,(c.w.μ (c.w.H c.v))⁻¹) c.v.2 :=
      (hasDerivAt_const c.v.2 c.v.1).prodMk (c.w.label_inverse c.box)
    dsimp only
    rw [c.W_comp,c.bderiv (c.smooth c.w.smooth_H) hd]
    simp only [zero_mul,zero_add]

theorem along_scaled_V (a : X) :
    Along 𝓕 v a (fun c : Σ₀ => fun y => c.ε⁻¹ • c.w.V y) := by
  have hg := (along_Z (i := i) (ρ := ρ) (L := L) (B := B) a).prod (along_W a)
  have hh : ContDiffAt ℝ ∞ (regular i (row (slope i))) (rest,0) :=
    regular_smooth rest_oblique (row_ne i rest_oblique.1 (slope_ne i))
  apply (hg.smooth (tend_Z.prodMk_nhds tend_W) hh).congr
  refine Eventually.of_forall fun c => Eventually.of_forall fun y => ?_
  dsimp only [W,Window.V,weak]
  rw [regular_smul]
  exact congrArg (c.ε⁻¹ • ·) (regular_scale i _ c.pos.ne' (slope i)).symm

theorem along_V (a : X) : Along 𝓕 v a (fun c : Σ₀ => c.w.V) := by
  apply ((Along.const (Uniform.tendsto amplitude)).smul (along_scaled_V a)).congr
  exact Eventually.of_forall fun c => Eventually.of_forall fun y => smul_inv_smul₀ c.pos.ne' _

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
