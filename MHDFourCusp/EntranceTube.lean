import MHDFourCusp.EntranceSlice

/-!
# Two-sided physical gradient estimates in a fixed tube

Both transverse coordinates remain free. A pressure minimum can be
chosen independently for every time, every y and every family.
The spatial radius and both constants are fixed before ε.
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

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}


def SmallTube (ε ρ : ℝ) :=
  ∀ i, upper i/lower i * ε ≤ (ρ/4/4)^2

theorem small_tube (hρ : 0 < ρ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), SmallTube ε ρ := by
  apply eventually_nhdsWithin_of_eventually_nhds
  change ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, upper i/lower i * ε ≤ (ρ/4/4)^2
  refine eventually_all.mpr fun i => ?_
  exact ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
    (show upper i/lower i * 0 < (ρ/4/4)^2 by rw [mul_zero]; positivity)).mono fun _ h => h.le

def InTube (i : Family) (u : Development (perturbedProblem ε ξ))
    (τ : Family → ℝ) (s : ℝ) (y : Y 2) (m ρ A B : ℝ) :=
  ∀ z, |z-m| < Tube.radius (lower i) (ρ/4) →
    event s z y ∈ u.dom ∧ Divergence.divB u.sol (event s z y) = 0 ∧
    A*ε / scale ε (τ i) s m z ≤ ‖fderiv ℝ u.sol (event s z y) db‖ ∧
    ‖fderiv ℝ u.sol (event s z y) db‖ ≤ B*ε / scale ε (τ i) s m z

theorem entrance_tube (i : Family) (hL : 0 < L) (ρ : ℝ) :
    ∃ A B, 0 < A ∧ 0 < B ∧
    ∀ {N q ε D r R ζ F p P C T U τ a x d ξ u}
      {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)},
    FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d →
    EntranceStrip N q ρ (ξ := ξ) u d w t → PlaneGap ε 1 R ρ L U τ a x i w →
    SmallTube ε ρ → ∀ s ∈ interior (Times ε τ i), ∀ y : Y 2,
    let f := actualChart u w ρ t
    ∀ m, Tube.Minimizes (spacingLine f s y) (ρ/4) m →
      InTube i u τ s y (locationLine f s y m) ρ A B := by
  obtain ⟨A,B,hA,hB,hh⟩ := Tube.physical_scale (lower_pos i) (upper_pos i)
    (abs_pos.mpr (slope_ne i)) (Leading.bound_pos i hL ρ)
  refine ⟨A,B,hA,hB,?_⟩
  intro N q ε D r R ζ F p P C T U τ a x d ξ u w t h g hg hρ s hs y f m hm z hz
  have he := h.time.pos
  have ht := mul_pos he (sub_pos.mpr (g.incoming _ (interior_subset hs)).2)
  have hx := fun a ha => (g.line hs y a ha).1
  have hd := g.slice hg h.threshold h.gain hs y
  have hb : upper i/lower i * (ε*(τ i-s)) ≤ (ρ/4/4)^2 :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right he.le
      (show τ i-s ≤ 1 by linarith only [(show s ∈ Times ε τ i from interior_subset hs).1]))
        (div_pos (upper_pos i) (lower_pos i)).le).trans (hρ i)
  obtain ⟨a',ha,heq,_⟩ := hd.root ht hm hb hx hz
  have ha' := Ioo_subset_Icc_self ha
  have hl := inner_label g.size.1 ha'
  have hp := h.bounded g hg hs hl y
  have hi := g.graph_mem hs hl y
  have hw : (actualChart u w ρ t).graph (event s a' y) = event s z y :=
    (event_graph _ _ _ _).trans (congrArg (fun z => event s z y) heq)
  dsimp only at hp hi
  rw [hw] at hp hi
  obtain ⟨h₁,h₂⟩ := hh hd ht hm hx ha' _ (div_nonneg (norm_nonneg _) he.le) hp.1 hp.2
  rw [heq] at h₁ h₂
  let v := scale ε (τ i) s (locationLine f s y m) z
  have hv : 0 < v := add_pos_of_pos_of_nonneg ht (Real.rpow_nonneg (abs_nonneg _) _)
  change A ≤ v * (‖fderiv ℝ u.sol (event s z y) db‖ / ε) at h₁
  change v * (‖fderiv ℝ u.sol (event s z y) db‖ / ε) ≤ B at h₂
  rw [←mul_div_assoc,le_div_iff₀ he,mul_comm v] at h₁
  rw [←mul_div_assoc,div_le_iff₀ he,mul_comm v] at h₂
  exact ⟨hi.1,hi.2,(div_le_iff₀ hv).mpr h₁,(le_div_iff₀ hv).mpr h₂⟩

end MHDFourCusp.Terminal
end
