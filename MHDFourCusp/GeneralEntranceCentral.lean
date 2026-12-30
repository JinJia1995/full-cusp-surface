import MHDFourCusp.GeneralEntranceIntercept

/-!
# The sharp coefficient at the central pressure label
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
local notation (name := entryCentral) "Σ₁" => Sample c i B J N k n

theorem central_price (c : PlaneBounds) (i : Family) (hB : 0 < B) (hJ : 1 < J)
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hn : 3 ≤ n) :
    ∃ D ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      s.l = 0 → s.t-s.u ≤ ε →
      |s.thickness s.target - ε*i.k*(s.t-s.u)| ≤ D*ε^2*(s.t-s.u) := by
  have slipBound := slip_words (c := c) (i := i) (B := B) hk hN hn hJ hk
  obtain ⟨A,hA,ha⟩ := physical_scale (f := slip) (fun s => pow_pos s.pos 2) slipBound
  obtain ⟨C,hC,hc⟩ := uniform_rate c i hB hJ hk hN hn
  let D := 4*J*centerCharge B J+A+C
  have small : ∀ᶠ ε : ℝ in 𝓝 0, 2*movement B J*ε^2 < 1 :=
    (show ContinuousAt (fun x : ℝ => 2*movement B J*x^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  refine ⟨max 0 D,le_max_left _ _,?_⟩
  filter_upwards [hc,small.filter_mono nhdsWithin_le_nhds] with ε rate tiny
  rintro s rfl hl hs
  have price : |step normalIndex s.slip s.target| ≤ A*s.ε^2 := by
    rw [← Real.norm_eq_abs]; exact ha s [normalIndex] le_rfl
  have stop := s.intercept_bound hk hn hJ hl hs tiny.le price
  have h := mul_le_mul_of_nonneg_right (rate s rfl) s.remaining.le
  rw [← abs_of_pos s.remaining,← abs_mul] at h
  rw [show s.thickness s.target - s.ε*i.k*(s.t-s.u) =
    (s.thickness s.target + (s.t-s.u)*step none s.thickness s.target) -
    (step none s.thickness s.target+s.ε*i.k)*(s.t-s.u) by ring]
  apply (abs_sub _ _).trans
  refine (add_le_add stop h).trans ?_
  rw [abs_of_pos s.remaining,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (sq_nonneg _)) s.remaining.le

/-- Uniform in the pressure label origin and transverse point, for
every remaining duration in the late part of the incoming strip. -/
theorem central_sharp (c : PlaneBounds) (i : Family) (hB : 0 < B) (hJ : 1 < J)
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hn : 3 ≤ n) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      s.l = 0 → s.t-s.u ≤ ε →
      (49/50)*i.k*ε*(s.t-s.u) ≤ s.thickness s.target ∧
      s.thickness s.target ≤ (51/50)*i.k*ε*(s.t-s.u) := by
  obtain ⟨D,_,price⟩ := central_price c i hB hJ hk hN hn
  filter_upwards [price,eventually_small D (div_pos i.k_pos (by norm_num : (0:ℝ) < 50))]
    with ε h small
  rintro s rfl hl hs
  have lim := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small s.pos.le)
    s.remaining.le
  obtain ⟨lo,hi⟩ := abs_le.mp (h s rfl hl hs)
  constructor <;> linarith only [lo,hi,lim]

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.central_price
#print axioms MHDFourCusp.MHD.General.Entry.Sample.central_sharp
