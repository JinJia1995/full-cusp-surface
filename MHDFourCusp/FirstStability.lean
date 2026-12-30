import MHDFourCusp.RegularFromData
import MHDFourCusp.FirstReference

/-!
# Stability with constants independent of the selected reference

Separate the regular estimates used by the energy argument from the
specific shape of the earlier graph. Only the reference and regularity
on its open domain enter the coefficient estimate. In particular we
can use the horizontal plane solution without changing any cusp time.
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8400
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field)
open scoped ContDiff

variable {B L r : ℝ} {N q : ℕ}

theorem energy_bound (N : ℕ) (hB : 0 < B) (hL : 0 < L) :
    ∃ (F : ℝ) (p : ℕ), 0 < F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {m n T U τ x}, Reference N ε B m L n T U τ x →
      Regular T U ε → Estimate N ε F p T U := by
  obtain ⟨c,hc,Q,hQ,hb⟩ := closed_ball
  obtain ⟨A,hA,ht⟩ := tame (isCompact_closedBall rest c) (convex_closedBall rest c)
    hb.positive N (planePower N) hL.le
  let M := sumCost (Orders N) (1/2) Q (A*(1+N))
  have hm : 0 < M := sumCost_pos _ (by norm_num) hQ (by positivity)
  obtain ⟨p,hp⟩ := uniform_damping (by positivity : 0 < M*(B+1)) horizon_pos
  refine ⟨8*Q/(1/2),p+losses N*N*2,by positivity,?_⟩
  filter_upwards [hp,nearby_uniform hc L] with ε power hs m n T U τ x ref reg R θ V hi b i0
  have d := assemble hb ht hA hs.1 hs.2.1 hs.2.2 hB ref reg hi b
  have hh := power τ ref.range
  rw [← constant_scale] at hh
  rw [pow_add]
  have cap (y : ℝ) : R y ≤ horizon/ε :=
    (hi.margin y).le.trans ((ref.graphs _ ⟨le_rfl,half_le_self (pow_pos hs.1 50).le⟩).upper y).le
  exact d.estimate hb cap (pow_pos hs.1 p) hh i0

theorem time_bound_on (N : ℕ) (hB : 0 < B) (hL : 0 < L) :
    ∃ (A : ℝ) (p : ℕ), 0 < A ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {m n T U τ x}, Reference N ε B m L n T U τ x →
      Regular T U ε → ∀ {R θ V}, Interior ε T R → Higher N ε R θ V (planeLift U) →
      under R θ (TimeControl N (A*(ε^p)⁻¹) (V-planeLift U)) := by
  obtain ⟨c,hc,_,_,hb⟩ := closed_ball
  obtain ⟨M,hM⟩ := coefficients (isCompact_closedBall rest c) hb.positive
  obtain ⟨A,hA,ht⟩ := tame (isCompact_closedBall rest c) (convex_closedBall rest c)
    hb.positive N (planePower N) hL.le
  let d := (B+1)*(1+Fintype.card Family)
  have hd : 0 < d := by unfold d; positivity
  have hm := hM.nonneg
  refine ⟨slopeCost N A M d,timeLoss N (planePower N),by unfold slopeCost; positivity,?_⟩
  filter_upwards [nearby_uniform hc L] with ε hs m n T U τ x ref reg R θ V hi b t ht' y hy j hj α
  have hu := higher_input hs.1 hs.2.1 hs.2.2 ref reg hi b
    (Nat.le_of_succ_le hj) _ ht' _ hy
  exact time_bound hM (convex_closedBall rest c) ht hA hd hu
    (envelope_bound hs.1 hs.2.1 (by positivity) τ _ N _) hj α

theorem pointwise_bound (N : ℕ) (hB : 0 < B) (hL : 0 < L) :
    ∃ (F : ℝ) (p : ℕ), 0 < F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {m n T U τ x}, Reference N ε B m L n T U τ x →
      Regular T U ε → Pointwise N ε F p T U := by
  obtain ⟨A,p,ha,hp⟩ := time_bound_on N hB hL
  obtain ⟨B,q,hb,hq⟩ := energy_bound N hB hL
  have ht : 0 < traceCost N A := by unfold traceCost; positivity
  refine ⟨64*traceCost N A*B,p*2+q,by positivity,?_⟩
  filter_upwards [hp,hq,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with ε h₁ h₂ he he' m n T U τ x ref good R θ V hi hR b i0 s hs k hk α z
  have hε : 0 < ε := he
  have h := b.restrict hs
  have hd := b.periods.sub (plane_periodic U)
  have reg := ref_smooth hε good hi b.time
  have hw : ∀ y, ContDiffAt ℝ ∞ (V-planeLift U) (push R (event s y)) :=
    hd.smooth (fun y hy => (b.regular s hs y hy).sub (reg s hs y hy))
  obtain ⟨hi',e⟩ := h₂ ref good hi h i0
  apply (hd.spaceJet α).uniform _ z
  intro y hy
  have hu := on_graph hR h.time hi.slope hw (h₁ ref good hi b s hs) hi' hk α hy
  have hle := mul_le_mul (trace_loss N p A hε (le_of_lt he')) e (energy_nonneg _ _ _ _)
    (mul_nonneg ht.le (inv_nonneg.mpr (pow_pos hε _).le))
  refine hu.trans ((mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_)
  rw [pow_add,mul_inv]
  ring

theorem stability (hN : 6 ≤ N) (hq : 2 ≤ q) (hB : 0 < B) (hL : 0 < L) :
    ∃ (F : ℝ) (p P : ℕ), 0 < F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {m n T U τ x}, Reference N ε B m L n T U τ x →
      Regular T U ε → Stability N q ε F p P T U := by
  obtain ⟨A,l,hA,ha⟩ := pointwise_bound N hB hL
  obtain ⟨F,p,hF,hf⟩ := energy_bound N hB hL
  refine ⟨F,p,q+l+1,hF,?_⟩
  filter_upwards [ha,hf,absorb A hA.le l q,absorb 64 (by norm_num) 0 q,
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε a₁ f₁ h₁ h₂ he hs m n T U τ x ref h R θ V hi hR b hI hE
  have he' : 0 < ε := he
  have hs' : ε ≤ 1 := le_of_lt hs
  let W := V - planeLift U
  have hd := b.periods.sub (plane_periodic U)
  have h₀ := left_mem_Icc.mpr b.time.1
  have hw : ∀ z ∈ cylinder, ContDiffAt ℝ ∞ W (push R (event 0 z)) :=
    fun z hz => (b.regular 0 h₀ z hz).sub (ref_smooth he' h hi b.time 0 h₀ z hz)
  have hD := initial_density hR hd hw N
  have hh : energy R 0 (raw N W) = datumEnergy N (initial W) :=
    congrArg (fun f : Space → ℝ => ∫ z in cylinder, f z) hD
  have hI₀ : IntegrableOn (squares R 0 (raw N W)) cylinder := hD.symm ▸ hI
  have hm := h₂ _ (hE.trans (pow_le_pow_of_le_one he'.le hs' (by omega)))
  rw [pow_zero,inv_one,mul_one] at hm
  obtain ⟨hb,sm⟩ := close_low hN he' hs' hq h hi hR b (a₁ ref h) hI₀
    (by rw [hh]; exact hm) (by rw [hh]; exact h₁ _ hE)
  refine ⟨fun s hs => (f₁ ref h hi (hb.restrict hs) hI₀).1,?_,sm⟩
  intro s hs
  rw [← hh]
  exact (f₁ ref h hi (hb.restrict hs) hI₀).2

theorem comparison_flat (hN : 6 ≤ N) (hq : 2 ≤ q) (hr : 0 < r) :
    ∃ (F : ℝ) (p P : ℕ), 0 < F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
    ∀ {V}, Regular (fun _ => τ Family.rightFast) V ε →
      ComparisonFromData N q ε F p P (fun _ => τ Family.rightFast) V := by
  obtain ⟨B,m,L,n,hB,_,hL,ref⟩ := Horizontal.flat_reference N hr
  obtain ⟨F,p,P,hF,st⟩ := stability hN hq hB hL
  refine ⟨F,p,P,hF,?_⟩
  filter_upwards [ref,st] with ε get compare D C T U τ a x g V v
  exact Stability.data (compare (get g v) v) v

end MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.energy_bound
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.comparison_flat
