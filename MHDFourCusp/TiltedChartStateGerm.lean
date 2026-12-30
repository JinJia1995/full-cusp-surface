import MHDFourCusp.TiltedChartOverlap

/-!
# Full pressure states and normalized words at an entrance

At a common graph point, the solution germ determines the entire
packed state germ, including the residual. Its quadratic bound pays
for the change of units with one power of the amplitude left over.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Topology
open PressureRows (Chart D)
open MaterialShrink (normalUnits)
open scoped ContDiff

variable {q q₀ : Chart} {x : Point} {ε A C : ℝ}

theorem state_germ_at_meeting (row : q.e = q₀.e) (meet : q.Φ x = q₀.Φ x)
    (h : Smooth q x) (h₀ : Smooth q₀ x) (field : q.u =ᶠ[𝓝 (q.graph x)] q₀.u) :
    state q =ᶠ[𝓝 x] state q₀ := by
  have pos := chart_germ_at_meeting (by rw [row]) h h₀ meet field
  have value : q.U =ᶠ[𝓝 x] q₀.U := by
    filter_upwards [pos,h.valid.graph_smooth.continuousAt.tendsto.eventually field] with y hy hu
    change q.u (q.graph y) = q₀.u (q.graph y) at hu
    rw [Chart.U,Chart.U,hu]
    simp only [Chart.graph,hy]
  filter_upwards [pos.eventuallyEq_nhds,value.eventuallyEq_nhds] with y hp hv
  simp only [state,pack,Chart.data,Chart.V,Chart.J,Chart.K,Chart.W,Chart.args,
    D,hp.fderiv_eq (𝕜 := ℝ),hv.fderiv_eq (𝕜 := ℝ),hv.eq_of_nhds,row]

theorem normalized_entry_smooth (ε : ℝ) (h : Smooth q x) :
    ContDiffAt ℝ ∞ (normalUnits ε ∘ state q) x :=
  (normalUnits (X := State) ε).contDiff.contDiffAt.comp x h.packed

/-- The change of units is invertible. Consequently it commutes with
all total directional derivatives, without a separate regularity test. -/
theorem normal_units_jet (he : ε ≠ 0) (f : Point → Q) (β : Word) (x : Point) :
    jet β (normalUnits ε ∘ f) x = normalUnits ε (jet β f x) := by
  let L : Q ≃L[ℝ] Q := ContinuousLinearEquiv.equivOfInverse (normalUnits ε)
    (normalUnits ε⁻¹) (by
      intro z
      change (z.1,z.2.1,(ε⁻¹)⁻¹ • ε⁻¹ • z.2.2) = z
      rw [inv_inv,smul_inv_smul₀ he]) (by
      intro z
      change (z.1,z.2.1,ε⁻¹ • (ε⁻¹)⁻¹ • z.2.2) = z
      rw [inv_inv,inv_smul_smul₀ he])
  induction β generalizing f with
  | nil => rfl
  | cons j β ih =>
    have letter : step j (normalUnits ε ∘ f) = normalUnits ε ∘ step j f := by
      funext y
      exact DFunLike.congr_fun (L.comp_fderiv (f := f) (x := y)) (Cartesian.e j)
    rw [jet_cons,letter,ih,jet_cons]

theorem normalized_entry_jet (he : 0 < ε) (he₁ : ε ≤ 1)
    (germ : state q =ᶠ[𝓝 x] state q₀) (β : Word)
    (ordinary : ‖jet β (state q₀) x‖ ≤ A)
    (residual : ‖(jet β (state q₀) x).2.2‖ ≤ (C+1)*ε^2) :
    ‖jet β (normalUnits ε ∘ state q) x‖ ≤ max A (C+1) := by
  rw [normal_units_jet he.ne',(jet_congr germ β).eq_of_nhds]
  let w := jet β (state q₀) x
  have hC := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans residual) (pow_pos he 2)
  have rem : ‖ε⁻¹ • w.2.2‖ ≤ C+1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_comm ε]
    exact residual.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one he.le he₁ (by decide)) hC)
  have hw := ordinary.trans (le_max_left A (C+1))
  change max ‖w.1‖ (max ‖w.2.1‖ ‖ε⁻¹ • w.2.2‖) ≤ max A (C+1)
  exact max_le ((norm_fst_le w).trans hw)
    (max_le ((norm_fst_le w.2).trans ((norm_snd_le w).trans hw)) (rem.trans (le_max_right _ _)))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.state_germ_at_meeting
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.normalized_entry_jet
