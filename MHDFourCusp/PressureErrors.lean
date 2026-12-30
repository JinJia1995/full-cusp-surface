import MHDFourCusp.PlaneGapLeading

/-!
# Error bounds for the pressure coordinate

We keep ε(τ−s) separate from ε. Loss of this factor in Jα would
give a spurious displacement of its zero at the terminal time.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open PlaneRays (X)
open scoped ContDiff

variable {ε η D r R ρ l t b d s y x₀ B : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {q : Point} {K : Set State}

namespace GapEstimate

variable {M H Y L E κ : ℝ}

def distance (ε t : ℝ) (q : Point) := |q.2| + ε * (t-q.1)
def variationCost (B M : ℝ) := B * (2*(1+M)+1)
def labelCost (B M : ℝ) := B*4 + B*M*8
def rateCost (L B M : ℝ) := L + B*M*4 + M * labelCost B M
def curveCost (D H Y M κ : ℝ) :=
  H*8 + κ*14*Y + (3*D*M + D*M)*16 + 3*D*M^2*32

theorem distance_nonneg (hp : 0 < ε) (ht : q.1 ≤ t) : 0 ≤ distance ε t q :=
  add_nonneg (abs_nonneg _) (mul_nonneg hp.le (sub_nonneg.mpr ht))

theorem div_power {a μ : ℝ} (n : ℕ) (hm : 1/2 < μ) (ha : |a| ≤ B) :
    |a / μ^n| ≤ B * 2^n := by
  have hp : 0 < μ := lt_trans (by norm_num) hm
  have he : μ⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  rw [div_eq_mul_inv,abs_mul,← inv_pow,abs_pow,abs_of_pos (inv_pos.mpr hp)]
  exact mul_le_mul ha (pow_le_pow_left₀ (inv_pos.mpr hp).le he _)
    (pow_nonneg (inv_pos.mpr hp).le _) ((abs_nonneg _).trans ha)

theorem cube_error {μ : ℝ} (hm : 1/2 < μ) :
    |(μ⁻¹)^3 - 1| ≤ 14*|μ-1| := by
  have hp : 0 < μ := lt_trans (by norm_num) hm
  have he : μ⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  have hi : |μ⁻¹-1| ≤ 2*|μ-1| := by
    rw [show μ⁻¹-1 = (1-μ)/μ by field_simp,abs_div,abs_sub_comm,abs_of_pos hp,
      div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hm.le (abs_nonneg (μ-1))]
  have hs : |(μ⁻¹)^2+μ⁻¹+1| ≤ 7 := by
    have hn := inv_pos.mpr hp
    rw [abs_of_nonneg (by positivity)]
    linarith only [he,pow_le_pow_left₀ hn.le he 2]
  rw [show (μ⁻¹)^3-1 = (μ⁻¹-1)*((μ⁻¹)^2+μ⁻¹+1) by ring,abs_mul]
  exact (mul_le_mul hi hs (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem label_error (w : Window i U l t b x₀ d R) (hq : q ∈ outgoing (Ioc l t) R)
    (hj : |w.j 0 0 q| ≤ B) (ha : |w.j 1 0 q| ≤ B) (hm : |w.μjet 1 0 q| ≤ M) :
    |w.Jα q| ≤ labelCost B M := by
  have hu : 1/2 < w.μjet 0 0 q := (w.μ_bounds hq).1
  have hd : |w.j 0 0 q * w.μjet 1 0 q| ≤ B*M := by
    rw [abs_mul]
    exact mul_le_mul hj hm (abs_nonneg _) ((abs_nonneg _).trans hj)
  rw [Window.Jα]
  refine (abs_sub _ _).trans ?_
  simpa only [labelCost,show (2:ℝ)^2 = 4 by norm_num,show (2:ℝ)^3 = 8 by norm_num]
    using add_le_add (div_power 2 hu ha) (div_power 3 hu hd)

theorem rate_error (w : Window i U l t b x₀ d R) (hq : q ∈ outgoing (Ioc l t) R)
    (hj : |w.j 0 0 q| ≤ B) (ha : |w.j 1 0 q| ≤ B) (hm : |w.μjet 1 0 q| ≤ M)
    (ht : |w.μjet 0 1 q| ≤ M*ε^2) (hσ : |w.σ q| ≤ M*ε^2)
    (hl : |w.j 0 1 q / w.μjet 0 0 q + ε*i.k| ≤ L*ε^2) :
    |w.Jt q + ε*i.k| ≤ rateCost L B M * ε^2 := by
  have hu : 1/2 < w.μjet 0 0 q := (w.μ_bounds hq).1
  have hd : |w.j 0 0 q * w.μjet 0 1 q| ≤ B*(M*ε^2) := by
    rw [abs_mul]
    exact mul_le_mul hj ht (abs_nonneg _) ((abs_nonneg _).trans hj)
  have hs : |w.σ q * w.Jα q| ≤ M*ε^2 * labelCost B M := by
    rw [abs_mul]
    exact mul_le_mul hσ (label_error w hq hj ha hm) (abs_nonneg _) ((abs_nonneg _).trans hσ)
  rw [Window.Jt,show ∀ a b c d : ℝ, a-b-c+d = (a+d)-b-c by intros; ring]
  exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add hl (div_power 2 hu hd))) hs)).trans_eq (by unfold rateCost; ring)

/-- D bounds the first two incoming jets divided by E. H and Y
bound the curvature and normalization errors in the same units. -/
theorem curve_error (w : Window i U l t b x₀ d R) (hq : q ∈ outgoing (Ioc l t) R)
    (hk : 0 < κ) (hj : |w.j 0 0 q| ≤ D*E) (ha : |w.j 1 0 q| ≤ D*E)
    (hb : |w.j 2 0 q - κ| ≤ H*E) (hμ : |w.μjet 0 0 q - 1| ≤ Y*E)
    (hm : |w.μjet 1 0 q| ≤ M) (hn : |w.μjet 2 0 q| ≤ M) :
    |w.Jαα q - κ| ≤ curveCost D H Y M κ * E := by
  have hu : 1/2 < w.μjet 0 0 q := (w.μ_bounds hq).1
  have hD := (abs_nonneg _).trans hj
  have hM := (abs_nonneg _).trans hm
  have hh := (cube_error hu).trans (mul_le_mul_of_nonneg_left hμ (by norm_num))
  have hv : |κ * ((w.μjet 0 0 q)⁻¹^3 - 1)| ≤ κ * (14*(Y*E)) := by
    rw [abs_mul,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left hh hk.le
  have hd : |3*w.j 1 0 q * w.μjet 1 0 q + w.j 0 0 q * w.μjet 2 0 q| ≤
      3*(D*E)*M + D*E*M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 3 by norm_num)]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hm
      (abs_nonneg _) (mul_nonneg (by norm_num) hD)) (mul_le_mul hj hn (abs_nonneg _) hD)
  have hs : |3*w.j 0 0 q * w.μjet 1 0 q ^ 2| ≤ 3*(D*E)*M^2 := by
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (show (0:ℝ) < 3 by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num))
      (pow_le_pow_left₀ (abs_nonneg _) hm _) (sq_nonneg _) (mul_nonneg (by norm_num) hD)
  have eq (A B C D k : ℝ) : A/D^3 - B/D^4 + C/D^5 - k =
      (A-k)/D^3 + k*((D⁻¹)^3-1) - B/D^4 + C/D^5 := by
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  rw [Window.Jαα,eq]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (div_power 3 hu hb) hv)) (div_power 4 hu hd)))
      (div_power 5 hu hs))).trans_eq (by unfold curveCost; ring)

end GapEstimate
end MHDFourCusp.Terminal
end
