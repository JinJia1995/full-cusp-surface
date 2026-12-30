import MHDFourCusp.EntranceCellRecovery

/-!
# Uniform longitudinal curvature on the incoming pressure strip

Differentiate the numerator identity in the old pressure label.
The error away from stationary points contains the new slope times
the derivative of the label Jacobian. Both factors can be estimated
in the old coordinates, without dividing by the small spacing.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.Reading
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open EntranceCell (chart spacing_germ)
open MHD.Linearized (timingData)

def jacPrice (i : Family) (ρ L : ℝ) :=
  96 * (L*(ρ+1) + (price i ρ)^3) * ((price i ρ)^2 + L*(ρ+1))

theorem slope_error {j k a u v f : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hj : 0 < j) (hp : j ≤ price i ρ) (hk : |k| ≤ L*(ρ+1))
    (ha : 1/2 < a) (ha' : a < 2) (hu : |u| ≤ ε) (hv : |v| ≤ ε)
    (hf : k - u*j^3 = f*a^3) :
    |f*3*a^2*(u*j^2 + v*k)| ≤ ε * jacPrice i ρ L := by
  have ha₀ : 0 < a := by linarith only [ha]
  have hp₀ := hj.trans_le hp
  have ht := (abs_nonneg k).trans hk
  have hf' : |f| ≤ 8 * (L*(ρ+1) + (price i ρ)^3) := by
    have hx := abs_sub k (u*j^3)
    rw [hf,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos ha₀,abs_of_pos hj] at hx
    have hy := (mul_le_of_le_one_left (pow_pos hj 3).le
      (hu.trans he')).trans (pow_le_pow_left₀ hj.le hp 3)
    have hz := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 1/2) ha.le 3) (abs_nonneg f)
    linarith only [hx,hy,hz,hk]
  have hh : |u*j^2 + v*k| ≤ ε*((price i ρ)^2 + L*(ρ+1)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos hj,mul_add]
    exact add_le_add (mul_le_mul hu (pow_le_pow_left₀ hj.le hp 2) (sq_nonneg _) he.le)
      (mul_le_mul hv hk (abs_nonneg _) he.le)
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos ha₀,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hf' (by norm_num : (0:ℝ) ≤ 3))
    (pow_le_pow_left₀ ha₀.le ha'.le 2) (sq_nonneg _) (by positivity)) hh
      (abs_nonneg _) (by positivity)).trans_eq (by unfold jacPrice; ring)

def curvPrice (i : Family) (ρ L : ℝ) :=
  16 * (loss i ρ L + jacPrice i ρ L + 15 * price i ρ * (5*(timingData i).curvature/4))

theorem jac_power {a j v : ℝ} (he : 0 < ε) (hj : 0 < j) (hp : j ≤ price i ρ)
    (ha : 1/2 < a) (ha' : a < 2) (hv : |v| ≤ ε) (heq : a = 1 + v*j) :
    |a^4 - 1| ≤ 15*ε*price i ρ := by
  have ha₀ : 0 < a := by linarith only [ha]
  rw [show a^4 - 1 = (a^3+a^2+a+1)*(a-1) by ring,abs_mul,
    abs_of_pos (by positivity : 0 < a^3+a^2+a+1),show a-1 = v*j by rw [heq]; ring,
    abs_mul,abs_of_pos hj,mul_assoc]
  have hx : a^3+a^2+a+1 ≤ 15 := by
    linarith only [ha',pow_le_pow_left₀ ha₀.le ha'.le 2,pow_le_pow_left₀ ha₀.le ha'.le 3]
  exact mul_le_mul hx (mul_le_mul hv hp hj.le he.le) (by positivity) (by norm_num)

theorem curvature_error {a n p h v : ℝ}
    (ha : 1/2 < a) (ha' : |a^4-1| ≤ 15*ε*price i ρ)
    (hh : |h| ≤ 5*(timingData i).curvature/4) (hn : |n| ≤ ε * loss i ρ L)
    (hp : |p| ≤ ε * jacPrice i ρ L) (heq : h - n = v * a^4 + p) :
    |v-h| ≤ ε * curvPrice i ρ L := by
  have hx := (abs_add_le n p).trans (add_le_add hn hp)
  have hy : |h * (a^4 - 1)| ≤ (5*(timingData i).curvature/4) * (15*ε*price i ρ) := by
    rw [abs_mul]
    exact mul_le_mul hh ha' (abs_nonneg _) ((abs_nonneg _).trans hh)
  have hz := (abs_add_le _ _).trans (add_le_add hx hy)
  rw [show n + p + h*(a^4 - 1) = (h-v)*a^4 by linarith only [heq],abs_mul,
    abs_sub_comm,abs_pow,abs_of_pos (by linarith only [ha] : 0 < a)] at hz
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 1/2) ha.le 4) (abs_nonneg (v-h))
  unfold curvPrice
  linarith only [hu,hz]

theorem same_curvature (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2)
    (t : Selection i (w.ch.state (τ i,a i)) (denom i ε)) :
    PressureWord.Hierarchy.curvature (chart u w ρ) (event s l y) = second (actualChart u w ρ t) (event s l y) := by
  have hx := (spacing_germ (u := u) t hs hl y).fderiv (𝕜 := ℝ)
  have hh : first (chart u w ρ) =ᶠ[𝓝 (event s l y)] first (actualChart u w ρ t) :=
    hx.mono fun _ hv => DFunLike.congr_fun hv db
  exact DFunLike.congr_fun (hh.fderiv_eq (𝕜 := ℝ)) db

end MHDFourCusp.Terminal.Reading
end
