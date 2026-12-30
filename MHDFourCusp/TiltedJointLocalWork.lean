import MHDFourCusp.TiltedJointLocal

/-!
# Absorption with a coefficient independent of the number of letters

The factor ε/m below multiplies the actual top density. Its constant
depends only on the uniform zeroth and first order bounds on the chart.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open PressureRows (Axis)
open LowerMaterial (axis_two apply_le)

variable {k : Cut} {x : Point} {m ε M L c P A B K C : ℝ}

theorem Core.charge (h : k.Core x m ε M L c P A B K C)
    (α : Word) {u T : ℝ} (hT : 0 ≤ T)
    (hu : u ≤ T * (k.radius α x)^2) :
    u ≤ (2*L*T)/m * k.highFlux α .t x := by
  have hm := h.transport.weight
  have hJ := h.transport.spacing
  have hz := (mul_le_mul_of_nonneg_right hJ (sq_nonneg (k.radius α x))).trans (h.point.radius_sq α)
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  refine (mul_le_mul_of_nonneg_right hu hm.le).trans ?_
  have hz' := mul_le_mul_of_nonneg_left hz hT
  linarith only [hz']

theorem Core.two_tests (h : k.Core x m ε M L c P A B K C) (α : Word)
    {z : State} {y : Axis → State} {r s : ℝ}
    (hz : ‖z‖ ≤ r) (hy : ∀ i, ‖y i‖ ≤ s) :
    let A₀ := Top.A k.q (k.F x)
    |k.g x * (2*A₀ (k.Z α x) z + ∑ i, 2*A₀ (k.Y α x i) (y i))| ≤
      B * (2*(A*k.radius α x*r) + 2*(2*(A*k.radius α x*s))) := by
  intro A₀
  have ha : ‖A₀‖ ≤ A := h.transport.metric
  have hb : |k.g x| ≤ B := h.transport.bound.lapse
  have test {u v : State} {R : ℝ} (hu : ‖u‖ ≤ k.radius α x) (hv : ‖v‖ ≤ R) :
      |2*A₀ u v| ≤ 2*(A*k.radius α x*R) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (apply_le (apply_le ha hu) hv) (by norm_num)
  have hz' := test (u := k.Z α x) (norm_fst_le (k.Z α x,k.Y α x)) hz
  have hy' (i : Axis) := test (u := k.Y α x i)
    ((norm_le_pi_norm (k.Y α x) i).trans (norm_snd_le (k.Z α x,k.Y α x))) (hy i)
  rw [abs_mul]
  exact mul_le_mul hb ((abs_add_le _ _).trans (add_le_add hz'
    ((Finset.abs_sum_le_sum_abs _ _).trans (axis_two hy')))) (abs_nonneg _) h.transport.bound.nonneg

theorem local_work_uniform (M L P A B : ℝ) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C₀ ≥ (0:ℝ), ∀ {k : Cut} {x : Point} {m ε c K C : ℝ},
      k.Core x m ε M L c P A B K C → k.Germs x → ∀ α : Word,
      |k.localWork α x| ≤ C₀*ε/m * k.highFlux α .t x := by
  obtain ⟨N,hN,ht⟩ := local_bounds M P
  let E := B * (2*A*localFactor P N + 4*A*P*N)
  have hN₀ := zero_le_one.trans hN
  have hE : 0 ≤ E := by unfold E localFactor; positivity
  refine ⟨2*L*E,by positivity,?_⟩
  intro k x m ε c K C h hg α
  obtain ⟨hz,hy⟩ := ht h hg α
  have h₀ : |k.localWork α x| ≤ E*ε*(k.radius α x)^2 := by
    refine (h.two_tests α hz hy).trans_eq ?_
    unfold E
    ring
  rw [mul_assoc (2*L) E ε]
  exact h.charge α (mul_nonneg hE h.transport.positive.le) h₀

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.local_work_uniform
