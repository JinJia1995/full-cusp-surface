import MHDFourCusp.GeneralEntranceLocal

/-!
# Time derivative of the pressure graph in the old ray coordinates
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryVelocity) "Σ₁" => Sample c i B J N k n

def baseSpeed (s : Σ₁) := eigenvalue i ∘ s.baseAt
def slip (s : Σ₁) (y : Point) := step none s.signal (s.returnMap y) * s.thickness y

theorem velocity_formula (s : Σ₁) (hk : 2 ≤ k) :
    step none s.atlas =ᶠ[𝓝 s.target] fun y => s.baseSpeed y - s.slip y := by
  refine (jet_congr (s.atlas_eq hk) [none]).trans ?_
  refine (s.returning_derivative s.position_local.self_of_nhds _).trans ?_
  filter_upwards [s.returning s.velocity,s.returning s.axis_long,s.density_eq hk] with y h g d
  have eq : PressureRows.label (Cartesian.e none) = 0 := PressureRows.label_t
  simp only [Function.comp_apply,h,g,correction,eq,zero_sub,smul_eq_mul,
    baseSpeed,baseAt,slip,d,density,neg_mul,mul_assoc,sub_eq_add_neg,zero_add]

theorem slip_words {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 3 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (fun (s : Σ₁) y => (s.ε^2)⁻¹ * s.slip y) := by
  have ht := transfer (c := c) (i := i) (B := B) (j := j)
    (by omega) (by omega) (by omega) hJ (by omega) (signal_time hk hN hn)
  apply (ht.smul (thickness_words hk hN (by omega) hJ h₂)).germ
  intro s
  filter_upwards with y
  simp only [slip,Function.comp_apply,smul_eq_mul,mul_assoc]

theorem baseAt_mem (s : Σ₁) : s.baseAt s.target ∈ c.K := by
  rw [baseAt,Function.comp_apply,s.return_at]; exact s.state_mem

theorem velocity_smooth (s : Σ₁) : ContDiffAt ℝ ∞ s.baseSpeed s.target :=
  (eigenvalue_smooth i (c.zone s.baseAt_mem).1).comp _ s.baseAt_smooth

theorem thickness_time (s : Σ₁) (hk : 2 ≤ k) (hN : 1 ≤ N) (hn : 3 ≤ n) (hJ : 1 < J) :
    step none s.thickness s.target =
      fderiv ℝ (eigenvalue i) (s.baseAt s.target) (step normalIndex s.baseAt s.target) -
      step normalIndex s.slip s.target := by
  have hs : DifferentiableAt ℝ s.slip s.target := by
    have h := (slip_words (c := c) (i := i) (B := B) hk hN hn hJ hk).1 s
    have he : s.slip = fun y => s.ε^2 * ((s.ε^2)⁻¹ * s.slip y) :=
      funext fun y => (mul_inv_cancel_left₀ (pow_pos s.pos 2).ne' _).symm
    rw [he]; exact (contDiffAt_const.mul h).differentiableAt (by simp)
  have e := (jet_congr (s.velocity_formula hk) [normalIndex]).self_of_nhds
  rw [thickness,(PressureWord.swap (s.atlas_smooth hk) none normalIndex).self_of_nhds]
  refine e.trans ?_
  have h := (eigenvalue_smooth i (c.zone s.baseAt_mem).1).differentiableAt (by simp)
  have v := (h.hasFDerivAt.comp s.target (s.baseAt_smooth.differentiableAt
    (by simp)).hasFDerivAt).sub hs.hasFDerivAt
  exact DFunLike.congr_fun v.fderiv (Cartesian.e normalIndex)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.velocity_formula
#print axioms MHDFourCusp.MHD.General.Entry.Sample.slip_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.baseAt_mem
#print axioms MHDFourCusp.MHD.General.Entry.Sample.velocity_smooth
#print axioms MHDFourCusp.MHD.General.Entry.Sample.thickness_time
