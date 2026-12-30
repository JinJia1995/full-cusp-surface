import MHDFourCusp.PeakSpeeds

/-!
# Response of the physical compression to longitudinal velocity
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

def data (V : ℝ → ℝ) := Prescribed.pair ψ V
def P (V : ℝ → ℝ) (i : Family) := compression (background b₀) (data V) i
def pureSlope (i : Family) := P 0 i
def peak := Bump.m*Hc
def curvature := Hc * deriv (deriv (deriv ψ)) q
def response (i : Family) := Hc * μ i

theorem peak_pos : 0 < peak := mul_pos Bump.m_pos Hc_pos
theorem curvature_pos : 0 < curvature := mul_pos Hc_pos Bump.third_q_pos
theorem response_pos (i : Family) : 0 < response i := mul_pos Hc_pos (μ_pos _)

theorem projected (V : ℝ → ℝ) (i : Family) (x : ℝ) :
    genuine i (background b₀) * projection b₀ (data V) i x =
      i.sign*Hc*ψ x + response i*V x := by
  have e : projection b₀ (data V) i x =
      (ψ x + c b₀ i * V x)/(2*(1+w b₀ i^2)) := by
    rw [projection,pressure_dual i critical_mem]
    simp [data,Prescribed.pair,Prescribed.acoustic]
  have hs : i.sign^2 = 1 := by rcases i.sign_cases with h|h <;> norm_num [h]
  rw [e,mul_div_assoc',← div_mul_eq_mul_div,genuine_weight critical_mem,weight_eq,speed,response]
  linear_combination Hc * μ i * V x * hs

theorem compression_eq {V : ℝ → ℝ} (h : ContDiff ℝ ∞ V) (i : Family) (x : ℝ) :
    P V i x = pureSlope i x + response i * deriv V x := by
  change genuine i (background b₀) * deriv (projection b₀ (data V) i) x = _
  rw [← deriv_const_mul_field,funext (projected V i),deriv_add
    ((differentiableAt_const (i.sign*Hc)).mul (Bump.smooth.differentiable (by simp) x))
    ((differentiableAt_const (response i)).mul (h.differentiable (by simp) x)),
    deriv_const_mul_field,deriv_const_mul_field]
  change _ = compression (background b₀) (pulse ψ) i x + _
  rw [projected_slope critical_mem,weight_eq]

theorem minimum (i : Family) : Localization.Minimum (pureSlope i) (a₀ i) τ₀ := by
  rw [← origin i]
  exact Localization.of_initial_test (bump.initial critical_mem) i

theorem value (i : Family) : pureSlope i (a₀ i) = -peak := by
  have e := (minimum i).normalized
  change 1/peak * _ = _ at e
  rw [div_mul_eq_mul_div,one_mul,div_eq_iff peak_pos.ne',neg_one_mul] at e
  exact e

theorem curvature_eq (i : Family) : deriv (deriv (pureSlope i)) (a₀ i) = curvature := by
  have odd (x : ℝ) : deriv (deriv (deriv ψ)) (-x) = -deriv (deriv (deriv ψ)) x := by
    have even (y : ℝ) : deriv (deriv ψ) (-y) = deriv (deriv ψ) y := by
      have e := deriv_comp_neg (deriv ψ) y
      simp only [bump.odd,deriv.neg] at e
      linarith only [e]
    have e := deriv_comp_neg (deriv (deriv ψ)) x
    rw [show (fun y => deriv (deriv ψ) (-y)) = deriv (deriv ψ) from funext even] at e
    linarith only [e]
  have e : pureSlope i = fun x => i.sign*Hc*deriv ψ x := by
    change compression _ (pulse ψ) _ = _
    rw [projected_slope critical_mem,weight_eq]
  rw [e,show deriv (fun x => i.sign*Hc*deriv ψ x) =
      (fun x => i.sign*Hc*deriv (deriv ψ) x) from funext fun _ => deriv_const_mul_field _,
    deriv_const_mul_field,curvature,a₀]
  rcases i.sign_cases with h|h <;> simp [h,odd]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.peak_pos
#print axioms MHDFourCusp.MHD.General.OnePeak.curvature_pos
#print axioms MHDFourCusp.MHD.General.OnePeak.response_pos
#print axioms MHDFourCusp.MHD.General.OnePeak.projected
#print axioms MHDFourCusp.MHD.General.OnePeak.compression_eq
#print axioms MHDFourCusp.MHD.General.OnePeak.minimum
#print axioms MHDFourCusp.MHD.General.OnePeak.value
#print axioms MHDFourCusp.MHD.General.OnePeak.curvature_eq
