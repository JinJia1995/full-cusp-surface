import MHDFourCusp.PeriodicGraph

/-!
# The pointwise bound on every attained slice

The power of ε may depend on the derivative count. There is no
loss depending on the second or a higher derivative of the graph.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s : ℝ} {n N : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field}

theorem Higher.restrict (b : Higher N ε R θ V W) (hs : s ∈ Icc 0 θ) :
    Higher N ε R s V W where
  time := ⟨hs.1,hs.2.trans b.time.2⟩
  smooth := fun _ ht => b.smooth _ ⟨ht.1,ht.2.trans hs.2⟩
  equation := fun _ ht => b.equation _ ⟨ht.1,ht.2.trans hs.2⟩
  periods := b.periods
  small := fun _ ht => b.small _ ⟨ht.1,ht.2.trans hs.2⟩
  first := fun _ ht => b.first _ ⟨ht.1,ht.2.trans hs.2⟩
  regular := fun _ ht => b.regular _ ⟨ht.1,ht.2.trans hs.2⟩
  localEq := fun _ ht => b.localEq _ ⟨ht.1,ht.2.trans hs.2⟩
  jets := fun _ ht => b.jets _ ⟨ht.1,ht.2.trans hs.2⟩

theorem uniform_time (N : ℕ) (hr : 0 < r) :
    ∃ (A : ℝ) (p : ℕ), 0 < A ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D C T U τ a x},
      Ready ε 1 D r C T U τ a x → ∀ {R θ V},
      Interior ε T R → Higher N ε R θ V (planeLift U) →
      under R θ (TimeControl N (A*(ε^p)⁻¹) (V-planeLift U)) := by
  obtain ⟨B,m,L,n,hB,_,hL,h⟩ := regular_reference N hr
  obtain ⟨c,hc,_,_,hb⟩ := closed_ball
  obtain ⟨M,hM⟩ := coefficients (isCompact_closedBall rest c) hb.positive
  obtain ⟨A,hA,ht⟩ := tame (isCompact_closedBall rest c) (convex_closedBall rest c)
    hb.positive N (planePower N) hL.le
  let d := (B+1)*(1+Fintype.card Family)
  have hd : 0 < d := by unfold d; positivity
  have hm := hM.nonneg
  refine ⟨slopeCost N A M d,timeLoss N (planePower N),by unfold slopeCost; positivity,?_⟩
  filter_upwards [h,nearby_uniform hc L] with ε he hs D C T U τ a x g R θ V hi b t ht' y hy j hj α
  have hu := higher_input hs.1 hs.2.1 hs.2.2 (he g) g.formation.regular hi b
    (Nat.le_of_succ_le hj) _ ht' _ hy
  exact time_bound hM (convex_closedBall rest c) ht hA hd hu
    (envelope_bound hs.1 hs.2.1 (by positivity) τ _ N _) hj α

theorem trace_loss (N p : ℕ) (A : ℝ) (he : 0 < ε) (hs : ε ≤ 1) :
    traceCost N (A*(ε^p)⁻¹) ≤ traceCost N A * (ε^(p*2))⁻¹ := by
  have h : 1 ≤ (ε^(p*2))⁻¹ := (one_le_inv₀ (pow_pos he _)).mpr (pow_le_one₀ he.le hs)
  have H : (A*(ε^p)⁻¹ * Fintype.card (Orders N))^2 =
      (A * Fintype.card (Orders N))^2 * (ε^(p*2))⁻¹ := by
    rw [pow_mul,← inv_pow]
    ring
  rw [traceCost,traceCost,H,add_mul]
  linarith only [h]

def Pointwise (N : ℕ) (ε F : ℝ) (p : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile) :=
  ∀ {R θ V}, Interior ε T R → ContDiff ℝ ∞ R → Higher N ε R θ V (planeLift U) →
    IntegrableOn (squares R 0 (raw N (V-planeLift U))) cylinder →
    ∀ s ∈ Icc 0 θ, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
      ‖spaceJet α (V-planeLift U) (push R (event s z))‖^2 ≤
        F*(ε^p)⁻¹*energy R 0 (raw N (V-planeLift U))

theorem pointwise (N : ℕ) (hr : 0 < r) :
    ∃ (F : ℝ) (p : ℕ), 0 < F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x → Pointwise N ε F p T U := by
  obtain ⟨A,p,ha,hp⟩ := uniform_time N hr
  obtain ⟨B,q,hb,hq⟩ := high_energy N hr
  have ht : 0 < traceCost N A := by unfold traceCost; positivity
  refine ⟨64*traceCost N A*B,p*2+q,by positivity,?_⟩
  filter_upwards [hp,hq,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with ε h₁ h₂ he he' D C T U τ a x g R θ V hi hR b i0 s hs k hk α z
  have hε : 0 < ε := he
  have h := b.restrict hs
  have hd := b.periods.sub (plane_periodic U)
  have reg := ref_smooth hε g.formation.regular hi b.time
  have hw : ∀ y, ContDiffAt ℝ ∞ (V-planeLift U) (push R (event s y)) :=
    hd.smooth (fun y hy => (b.regular s hs y hy).sub (reg s hs y hy))
  obtain ⟨hi',e⟩ := h₂ g hi h i0
  apply (hd.spaceJet α).uniform _ z
  intro y hy
  have hu := on_graph hR h.time hi.slope hw (h₁ g hi b s hs) hi' hk α hy
  have hle := mul_le_mul (trace_loss N p A hε (le_of_lt he')) e (energy_nonneg _ _ _ _)
    (mul_nonneg ht.le (inv_nonneg.mpr (pow_pos hε _).le))
  refine hu.trans ((mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_)
  rw [pow_add,mul_inv]
  ring

end MHDFourCusp.MHD.CartesianEnergy
end
