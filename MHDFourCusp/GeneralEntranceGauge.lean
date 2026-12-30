import MHDFourCusp.GeneralEntranceUniform
import MHDFourCusp.Pressure

/-!
# Pressure normalization and the physical label derivative at the plane tip
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}


/-- The fixed clock factor of the joint estimates is retained. The
ratio between the physical compression and this factor is absorbed
in the label derivative of the pressure coordinate. -/
def gauge (i : Family) (b : ℝ) := -i.k / genuine i (background b)

theorem gauge_ne (i : Family) (hb : b ∈ fields) : gauge i b ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr i.k_pos.ne') (genuine_ne i (background_oblique hb))

theorem gauge_rate (i : Family) (hb : b ∈ fields) (ε : ℝ) :
    fderiv ℝ (eigenvalue i) (background b)
      (Pressure.normalized i (background b) (Pressure.row (ε*gauge i b))) = -ε*i.k := by
  have hr : Pressure.normalized i (background b) (Pressure.row (ε*gauge i b)) =
      (ε*gauge i b) • column i (background b) := by
    simp [Pressure.normalized,Pressure.row_column,gamma]
  rw [hr,map_smul,smul_eq_mul]
  change ε * gauge i b * genuine i (background b) = _
  rw [mul_assoc,gauge,div_mul_cancel₀ _ (genuine_ne i (background_oblique hb))]
  ring

def rayPressure (i : Family) (U : Profile) := fun q => pulled U (X U i) q p

def mark (i : Family) (b ε : ℝ) (U : Profile) (z : State) (q : Point) :=
  (rayPressure i U q - z p)/(ε*gauge i b)

def jac (i : Family) (b ε : ℝ) (U : Profile) (q : Point) :=
  Commuted.L (rayPressure i U) q / (ε*gauge i b)

theorem rayPressure_smooth (bg : Background R U b c.K)
    (att : Attained R U i u y) : ContDiffAt ℝ ∞ (rayPressure i U) (u,y) := by
  have huv : ContDiffAt ℝ ∞ (pulled U (X U i)) (u,y) :=
    (bg.smooth (graph (X U i) (u,y)) att.below).self_of_nhds.comp (u,y) (contDiffAt_fst.prodMk att.travel.smooth)
  exact (coord p).contDiff.contDiffAt.comp (u,y) huv

theorem mark_derivative (bg : Background R U b c.K) (att : Attained R U i u y) (z : State) :
    HasDerivAt (fun y => mark i b ε U z (u,y)) (jac i b ε U (u,y)) y := by
  have hd := (rayPressure_smooth bg att).differentiableAt (by simp)
  exact ((hd.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y u).prodMk
    (hasDerivAt_id y))).sub_const (z p)).div_const (ε*gauge i b)

theorem pressure_trace (h : PlaneRate.Incoming i U (X U i) b a t z v vel) :
    Tendsto (fun u => Commuted.L (rayPressure i U) (u,a)) (𝓝[<] t)
      (𝓝 (v*(gamma*z p))) := by
  have h₀ : coord p (v • column i z) = v*(gamma*z p) := by
    rw [map_smul,smul_eq_mul]
    rfl
  rw [← h₀]
  apply (((coord p).continuous.tendsto _).comp h.numerator).congr'
  filter_upwards [h.live] with s hs
  have hd := hs.2.1.diff.comp (s,a) (Interaction.graph_hasFDerivAt hs.1.diff).differentiableAt
  change coord p _ = fderiv ℝ ((coord p) ∘ (U ∘ graph (X U i))) (s,a) (0,1)
  rw [fderiv_comp _ (coord p).differentiableAt hd,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,(Interaction.graph_derivatives hs.1.diff hs.2.1.diff).2]

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.gauge_ne
#print axioms MHDFourCusp.MHD.General.gauge_rate
#print axioms MHDFourCusp.MHD.General.rayPressure_smooth
#print axioms MHDFourCusp.MHD.General.mark_derivative
#print axioms MHDFourCusp.MHD.General.pressure_trace
