import MHDFourCusp.GeneralCompareTrace
import MHDFourCusp.GraphBootstrap

/-!
# The initial energy closes the comparison on every attained prefix
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {N P k j n : ℕ} {β ε θ r B L c A C : ℝ} {K : Set State}
  {φ : ℝ → State} {d : PlaneBounds} {R G T : ℝ → ℝ} {τ : Family → ℝ}
  {U : PlaneRays.Profile} {V W : Field} {z : Point} {w : PlaneRays.Profile}
variable {p q : ℕ}

theorem improve_low (hN : 6 ≤ N) (he : 0 < ε) (hs : ε ≤ 1) (hq : 2 ≤ q)
    (h : General.Reference N n β φ ε B L d τ G T U) (hi : Interior ε G R) (hr : ContDiff ℝ ∞ R)
    (b : Attained N R θ V (planeLift U)) (hp : Pointwise N ε A p G U)
    (h0 : IntegrableOn (squares R 0 (raw N (V-planeLift U))) cylinder)
    (hb : 64*energy R 0 (raw N (V-planeLift U)) ≤ (ε^q/2)^2)
    (hc : A*(ε^p)⁻¹*energy R 0 (raw N (V-planeLift U)) ≤ (ε^q/2)^2) :
    Higher N ε R θ V (planeLift U) ∧
      ∀ s ∈ Icc 0 θ, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
        ‖spaceJet α (V-planeLift U) (push R (event s z))‖ ≤ ε^q/2 := by
  have ha : 0 < ε^2 := pow_pos he _
  have small : ε^q/2 ≤ ε^2/2 := by
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one he.le hs hq) zero_le_two
  have hs₀ := left_mem_Icc.mpr b.time.1
  have smooth : ∀ z ∈ CartesianEnergy.cylinder, ContDiffAt ℝ ∞ (V-planeLift U) (push R (event 0 z)) :=
    fun z hz => (b.regular 0 hs₀ z hz).sub (lift_smooth h hi b.time 0 hs₀ z hz)
  have init : Low N (ε^2) R 0 (V-planeLift U) := by
    intro t ht z hz k hk α
    have ht' := le_antisymm ht.2 ht.1
    subst t
    have hv := initial_sup hr (b.periods.sub (plane_periodic U)) smooth h0
      (by omega : k+3 ≤ N) α z
    exact (le_of_sq_le_sq (hv.trans hb) (by positivity)).trans (small.trans (half_le_self ha.le))
  have improve (s) (hs' : s ∈ Icc 0 θ) (hl : Low N (ε^2) R s (V-planeLift U)) :
      Low N (ε^2/2) R s (V-planeLift U) := by
    have u := b.higher hN he hs hs' hl
    intro t ht z hz k hk α
    have hv := hp hi hr u h0 t ht k (by omega) α z
    exact (le_of_sq_le_sq (hv.trans hc) (by positivity)).trans small
  have hi' := propagate_low ha b.time.1 b.variation init improve
  have u := b.higher hN he hs (right_mem_Icc.mpr b.time.1) hi'
  exact ⟨u,fun t ht k hk α z =>
    le_of_sq_le_sq ((hp hi hr u h0 t ht k hk α z).trans hc) (by positivity)⟩

theorem uniform_stability (hN : 6 ≤ N) (hq : 2 ≤ q) (d : PlaneBounds)
    (hB : 0 < B) (hL : 0 < L) :
    ∃ (F : ℝ) (p P : ℕ), 0 < F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {β φ n τ G T U}, β ∈ fields → (∀ y, G y ≤ d.L/ε) →
        General.Reference N n β φ ε B L d τ G T U → Stability N q ε F p P G U := by
  obtain ⟨A,l,hA,ha⟩ := uniform_pointwise N d hB hL
  obtain ⟨F,p,hF,hf⟩ := uniform_energy N d hB hL
  refine ⟨F,p,q+l+1,hF,?_⟩
  filter_upwards [ha,hf,absorb A hA.le l q,absorb 64 (by norm_num) 0 q,
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε a₁ f₁ h₁ h₂ he hs β φ n τ G T U hβ hG g R θ V hi hR b hI hE
  have he' : 0 < ε := he
  have hs' : ε ≤ 1 := le_of_lt hs
  let W := V - planeLift U
  have hd := b.periods.sub (plane_periodic U)
  have h₀ := left_mem_Icc.mpr b.time.1
  have hw : ∀ z ∈ CartesianEnergy.cylinder, ContDiffAt ℝ ∞ W (push R (event 0 z)) :=
    fun z hz => (b.regular 0 h₀ z hz).sub (lift_smooth g hi b.time 0 h₀ z hz)
  have hD := initial_density hR hd hw N
  have hh : energy R 0 (raw N W) = datumEnergy N (initial W) :=
    congrArg (fun f : Space → ℝ => ∫ z in cylinder, f z) hD
  have hI₀ : IntegrableOn (squares R 0 (raw N W)) cylinder := hD.symm ▸ hI
  have hm := h₂ _ (hE.trans (pow_le_pow_of_le_one he'.le hs' (by omega)))
  rw [pow_zero,inv_one,mul_one] at hm
  obtain ⟨hb,sm⟩ := improve_low hN he' hs' hq g hi hR b (a₁ hβ hG g) hI₀
    (by rw [hh]; exact hm) (by rw [hh]; exact h₁ _ hE)
  refine ⟨fun s hs => (f₁ hβ hG g hi (hb.restrict hs) hI₀).1,?_,sm⟩
  intro s hs
  rw [← hh]
  exact (f₁ hβ hG g hi (hb.restrict hs) hI₀).2

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.improve_low
#print axioms MHDFourCusp.MHD.General.Comparison.uniform_stability
