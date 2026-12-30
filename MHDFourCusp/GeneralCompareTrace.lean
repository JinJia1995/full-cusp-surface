import MHDFourCusp.GeneralCompareEnergy
import MHDFourCusp.GraphPointwise

/-!
# Time and pointwise control on smooth interior graphs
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
  {U V W : Field} {z : Point} {w : PlaneRays.Profile}

theorem uniform_time_control (N : ℕ) (d : PlaneBounds) (hB : 0 < B) (hL : 0 < L) :
    ∃ (A : ℝ) (p : ℕ), 0 < A ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {β φ n τ G T U},
      β ∈ fields → General.Reference N n β φ ε B L d τ G T U → ∀ {R θ V},
      Interior ε G R → Higher N ε R θ V (planeLift U) →
      under R θ (TimeControl N (A*(ε^p)⁻¹) (V-planeLift U)) := by
  obtain ⟨r,hr,K,_,_,hk,hv,hsub,hb⟩ := common_current
  obtain ⟨M,hM⟩ := coefficients hk hb.positive
  obtain ⟨A,hA,ht⟩ := tame hk hv hb.positive N (planePower N) hL.le
  let E := (B+1)*(1+Fintype.card Family)
  have hd : 0 < E := by unfold E; positivity
  have hm := hM.nonneg
  refine ⟨slopeCost N A M E,timeLoss N (planePower N),by unfold slopeCost; positivity,?_⟩
  filter_upwards [nearby_uniform hr L] with ε hs β φ n τ G T U hβ g R θ V hi b t ht' y hy j hj α
  have hu := jet_input g hi hs.2.2 (hsub β hβ) b (Nat.le_of_succ_le hj) _ ht' _ hy
  exact time_bound hM hv ht hA hd hu (envelope_bound hs.1 hs.2.1 (by positivity) τ _ N _) hj α

theorem uniform_pointwise (N : ℕ) (d : PlaneBounds) (hB : 0 < B) (hL : 0 < L) :
    ∃ (F : ℝ) (p : ℕ), 0 < F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {β φ n τ G T U}, β ∈ fields → (∀ y, G y ≤ d.L/ε) →
        General.Reference N n β φ ε B L d τ G T U → Pointwise N ε F p G U := by
  obtain ⟨A,p,ha,hp⟩ := uniform_time_control N d hB hL
  obtain ⟨E,q,hb,hq⟩ := uniform_energy N d hB hL
  have ht : 0 < traceCost N A := by unfold traceCost; positivity
  refine ⟨64*traceCost N A*E,p*2+q,by positivity,?_⟩
  filter_upwards [hp,hq,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with ε h₁ h₂ he he' β φ n τ G T U hβ hG g R θ V hi hR b i0 s hs k hk α z
  have hε : 0 < ε := he
  have h := b.restrict hs
  have hd := b.periods.sub (plane_periodic U)
  have reg := lift_smooth g hi b.time
  have hw : ∀ y, ContDiffAt ℝ ∞ (V-planeLift U) (push R (event s y)) :=
    hd.smooth (fun y hy => (b.regular s hs y hy).sub (reg s hs y hy))
  obtain ⟨hi',e⟩ := h₂ hβ hG g hi h i0
  apply (hd.spaceJet α).uniform _ z
  intro y hy
  have hu := on_graph hR h.time hi.slope hw (h₁ hβ g hi b s hs) hi' hk α hy
  have hle := mul_le_mul (trace_loss N p A hε (le_of_lt he')) e (energy_nonneg _ _ _ _)
    (mul_nonneg ht.le (inv_nonneg.mpr (pow_pos hε _).le))
  refine hu.trans ((mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_)
  rw [pow_add,mul_inv]
  ring

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.uniform_time_control
#print axioms MHDFourCusp.MHD.General.Comparison.uniform_pointwise
