import MHDFourCusp.EntrancePoints

/-!
# The error measured in the pressure frame

The first spatial derivative of the plane solution can already be
very large on the entrance. The relevant norm multiplies each
spatial column by the reference spacing. After division by ε,
smallness of the unweighted physical error through order one still
gives a gain of a full power of ε.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

def price (i : Family) (ρ : ℝ) :=
  1 + 3*i.k/2 + 3*(timingData i).curvature/4*ρ^2

theorem price_one (i : Family) (ρ : ℝ) : 1 ≤ price i ρ := by
  have hk := i.k_pos
  have hc := (timingData i).curvature_pos
  unfold price
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem PlaneGap.price_bound (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (he : EntranceTime ε C τ) (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) :
    0 < w.J (s,b) ∧ w.J (s,b) ≤ price i ρ := by
  have ht := he.control hs
  have hc := (timingData i).curvature_pos
  have hk := i.k_pos
  have hε := he.pos
  refine ⟨w.J_pos (he.point hs hg.size.2 hb) ht.1.2,?_⟩
  have h₁ : 3*ε*i.k/2 ≤ 3*i.k/2 := by
    linarith only [mul_le_mul_of_nonneg_right he.small hk.le]
  have h₂ : b^2 ≤ ρ^2 := by simpa using pow_le_pow_left₀ (abs_nonneg b) hb 2
  refine (hg.shape _ (Ioo_subset_Ioc_self ht.1) _ hb).2.trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  exact ((mul_le_of_le_one_right (by positivity : 0 ≤ 3*ε*i.k/2)
    (by linarith only [hs.1] : τ i-s ≤ 1)).trans h₁).trans (le_add_of_nonneg_left zero_le_one)

structure CloseAt (u : Development (perturbedProblem ε ξ)) (d : Development (planeProblem ε))
    (w : Reference ε 1 R U τ a x i) (v : Point) (y : Y 2) (N q : ℕ) : Prop where
  inside : w.base v y ∈ u.dom
  smooth : ContDiffAt ℝ ∞ u.sol (w.base v y)
  magnetic : Divergence.divB u.sol (w.base v y) = 0
  equation : ∀ᶠ z in 𝓝 (w.base v y), Divergence.SolvesAt u.sol z
  small : ∀ k, k+3 ≤ N → ∀ α : Word k,
    ‖spaceJet α (u.sol-d.sol) (w.base v y)‖ ≤ ε^q/2

theorem Prepared.close (h : Prepared N q ε D r R ρ L ζ F p P C T U τ a x d)
    (he : EntranceTime ε C τ) (w : Reference ε 1 R U τ a x i)
    (hu : Arrival N q F p T U u) (hs : s ∈ Times ε τ i) (hρ : ρ < R/4) (hb : |b| ≤ ρ)
    (y : Y 2) : CloseAt u d w (s,b) y N q := by
  obtain ⟨ht,hz,hg⟩ := h.inside he w hs hρ hb y
  refine ⟨hu.inside hz,hu.regular _ hz ht,hu.divB hz ht,
    MaterialPath.solves_near u (Subset.refl Ω) (hu.inside hz) ht,?_⟩
  intro k hk α
  have heq := (Filter.EventuallyEq.refl _ u.sol).sub hg
  have eq : spaceJet α (u.sol-d.sol) (w.base (s,b) y) =
      spaceJet α (u.sol-planeLift U) (w.base (s,b) y) :=
    (PressureWord.jet_congr heq ((List.ofFn α).map some)).eq_of_nhds
  rw [eq]
  exact hu.small _ hz ht k hk α

namespace CloseAt
variable {v : Point} {y : Y 2} (a₀ : CloseAt u d w v y N q)
include a₀

theorem value (hN : 6 ≤ N) :
    dist (u.sol (w.base v y)) (d.sol (w.base v y)) ≤ ε^q/2 := by
  have ht := a₀.small 0 (by omega) (fun _ => 0)
  rw [CartesianEnergy.spaceJet_zero,Pi.sub_apply,← dist_eq_norm] at ht
  exact ht

theorem spatial (hN : 6 ≤ N) (hd : ContDiffAt ℝ ∞ d.sol (w.base v y)) (j : Fin 3) :
    dist (fderiv ℝ u.sol (w.base v y) (Divergence.dx j))
      (fderiv ℝ d.sol (w.base v y) (Divergence.dx j)) ≤ ε^q/2 := by
  let β : Word 0 := fun _ => 0
  have h₁ := a₀.small _ (by show 0+[j].length+3 ≤ N; simp; omega)
    (CartesianEnergy.appendWord β [j])
  rw [← CartesianEnergy.step_spaceJet,CartesianEnergy.spaceJet_zero] at h₁
  change ‖fderiv ℝ (u.sol-d.sol) _ (Divergence.dx j)‖ ≤ _ at h₁
  erw [fderiv_sub (a₀.smooth.differentiableAt (by simp)) (hd.differentiableAt (by simp)),
    ContinuousLinearMap.sub_apply,← dist_eq_norm] at h₁
  exact h₁

theorem weighted_bound (hN : 6 ≤ N) (hd : ContDiffAt ℝ ∞ d.sol (w.base v y)) (hq : 2 ≤ q)
    (he : 0 < ε) (he' : ε ≤ 1) {M : ℝ} (hm : 1 ≤ M) (hj : 0 < w.J v) (hj' : w.J v ≤ M) :
    dist (weighted (w.J v) (jetAt u.sol (w.base v y)))
      (weighted (w.J v) (jetAt d.sol (w.base v y))) ≤ M*ε^2 := by
  have hv : ε^q/2 ≤ ε^2 :=
    (half_le_self (pow_pos he q).le).trans (pow_le_pow_of_le_one he.le he' hq)
  have ha (j : Fin 3) : dist (w.J v • fderiv ℝ u.sol (w.base v y) (Divergence.dx j))
      (w.J v • fderiv ℝ d.sol (w.base v y) (Divergence.dx j)) ≤ M*ε^2 := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hj]
    exact mul_le_mul hj' ((a₀.spatial hN hd j).trans hv) dist_nonneg (by linarith)
  simp only [weighted,jetAt,Prod.dist_eq,max_le_iff]
  refine ⟨((a₀.value hN).trans hv).trans (le_mul_of_one_le_left (sq_nonneg _) hm),ha 0,?_⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hm) (sq_nonneg _))).mpr
  intro j
  rw [Pi.sub_apply,← dist_eq_norm]
  exact ha j.succ

end CloseAt
end MHDFourCusp.Terminal
end
