import MHDFourCusp.TiltedRestart27Agreement
import MHDFourCusp.TiltedRestart27Tail

/-!
# Regular arrival without a support restriction on the perturbation

The actual development in this statement is for the unmodified data.
Local equality of solutions, and not just convergence of energies,
passes the full collection of estimates to that development.
-/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Solenoidal
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open FullBoundary
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {T : ℝ → ℝ} {ε r D B m L F c : ℝ} {n N p P q : ℕ}
    {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {ξ : Space → State}

/-- Strict smallness is used only for the truncation. No quantitative
gap from the boundary of the data ball is imposed. -/
theorem arrival_of_strict (hN : 6 ≤ N) (h : Ready ε 1 D r C T U τ a x)
    (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hc' : 8*ε^P+L*ε ≤ c)
    (ref : Reference N ε B m L n T U τ x) (est : ComparisonFromData N q ε F p P T U)
    (hF : 0 ≤ F) (smooth : ContDiff ℝ ∞ ξ) (loop : GraphStep.Periods ξ)
    (mass : IntegrableOn (datumDensity N ξ) cylinder) (strict : datumEnergy N ξ < ε^(2*P))
    (div : ∀ z, Divergence.datumDiv ξ z = 0) :
    ∃ d : Development (perturbedProblem ε ξ), Arrival N q F p T U d := by
  have hp := h.formation.endpoints.separation.positive
  have reach {R : ℝ → ℝ} (hr : Roof ε T R) (H : ℝ) {δ : ℝ} (hδ : 0 < δ) :
      ∃ (η : Space → State) (V : Field),
        Prefix R 1 (datum ε η) V ∧ (∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) ∧
        (∀ y : Space, |y 0| ≤ H → η y = ξ y) ∧
        (∀ s ∈ Icc (0:ℝ) 1, IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder ∧
          energy R s (raw N (V-planeLift U)) ≤ F*(ε^p)⁻¹*(datumEnergy N ξ+δ)) ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
          ‖spaceJet α (V-planeLift U) (push R (event s z))‖ ≤ ε^q/2 := by
    obtain ⟨η,loc,small,_,same,limit⟩ := trim_strict smooth loop div mass strict H hδ
    obtain ⟨V,v,vs,paid,low⟩ := reach_roof hN h hr he ball.safe hc hc' ref est loc small
    refine ⟨η,V,v,vs,same,?_,low⟩
    intro s hs
    exact ⟨(paid s hs).1,(paid s hs).2.trans (mul_le_mul_of_nonneg_left limit (by positivity))⟩
  have finite {R : ℝ → ℝ} (hr : Roof ε T R) (H : ℝ) :
      ∃ (η : Space → State) (V : Field),
        Prefix R 1 (datum ε η) V ∧ (∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) ∧
        ∀ y : Space, |y 0| ≤ H → η y = ξ y := by
    obtain ⟨η,V,v,vs,same,_⟩ := reach hr H zero_lt_one
    exact ⟨η,V,v,vs,same⟩
  have hr := Roof.shifted hp h ref.toOnGraph (half_lt_self (pow_pos hp 50)) le_rfl
  obtain ⟨f,_⟩ := sew hr ball (finite hr)
  obtain ⟨d,hd,hu,-⟩ := Cauchy.maximal domain_open (Subset.refl Ω) f
  have point (z) (hz : z ∈ openRoof (lowered T (ε^50/2))) :
      z ∈ d.dom ∧ MaterialPath.physicalDiv d z = 0 ∧ d.sol z ∈ MHD.oblique ∧
      (0 < clock z → ContDiffAt ℝ ∞ d.sol z ∧
        ∀ k, k+3 ≤ N → ∀ α : Word k, ‖spaceJet α (d.sol-planeLift U) z‖ ≤ ε^q/2) := by
    obtain ⟨R,hR,hy⟩ := shifted_inside h ref hz
    obtain ⟨inside,magnetic,oblique,regular,germs⟩ := agree hR ball hd div (finite hR)
    refine ⟨inside hy,magnetic _ hy,oblique _ hy,?_⟩
    intro ht
    refine ⟨regular _ hy ht,?_⟩
    obtain ⟨η,V,v,vs,same,_,low⟩ := reach hR (span z+1) zero_lt_one
    have eq := (germs z hy ht _ (lt_add_one _) η V v vs same).sub
      (Filter.EventuallyEq.refl _ (planeLift U))
    obtain ⟨s,hs,he⟩ := hR.parameter (openRoof.closed hy)
    intro k hk α
    have heq : spaceJet α (d.sol-planeLift U) z = spaceJet α (V-planeLift U) z :=
      (PressureWord.jet_congr eq ((List.ofFn α).map some)).eq_of_nhds
    rw [heq]
    have hb := low s hs k hk α (Cartesian.spaceProj 2 z)
    rwa [he] at hb
  refine ⟨d,hd,hu,?_,fun z hz => (point z hz).1,fun z hz => (point z hz).2.1,
    fun z hz => (point z hz).2.2.1,fun z hz ht => ((point z hz).2.2.2 ht).1,
    fun z hz ht => ((point z hz).2.2.2 ht).2⟩
  intro R hR s hs
  obtain ⟨_,_,_,regular,germs⟩ := agree hR ball hd div (finite hR)
  have cont := cut_density hR hs N regular
    (ref_smooth hp h.formation.regular hR.toInterior (right_mem_Icc.mpr zero_le_one))
  refine cut_exhaustion hR hs cont ?_
  intro H δ hδ
  obtain ⟨η,V,v,vs,same,paid,_⟩ := reach hR H hδ
  exact ⟨V,fun z hz ht room => germs z hz ht H room η V v vs same,
    paid s (Ioo_subset_Icc_self hs)⟩

theorem regular_unbounded (hN : 6 ≤ N) (hq : 2 ≤ q) :
    ∃ (D r R ρ F : ℝ) (C H I : Family → ℝ) (p P : ℕ), 0 < D ∧ 0 < r ∧
      R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧ 0 < F ∧ 0 < P ∧
      (∀ i, 0 < C i ∧ 0 < H i ∧ 0 < I i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
        PlaneConclusion ε 1 D r C T U τ a x d ∧
        (∀ i, ∃ w : Terminal.Reference ε 1 R U τ a x i,
          Terminal.Dynamics ε D r R ρ (H i) (I i) C T U τ a x d i w) ∧
        ∀ ξ : Space → State, ContDiff ℝ ∞ ξ → GraphStep.Periods ξ →
          IntegrableOn (datumDensity N ξ) cylinder → datumEnergy N ξ < ε^(2*P) →
          (∀ z, Divergence.datumDiv ξ z = 0) →
          ∃ d : Development (perturbedProblem ε ξ), Arrival N q F p T U d := by
  obtain ⟨D,r,R,ρ,B,m,L,F,C,H,I,n,p,P,hD,hr,hR,hρ,_,_,_,hF,hi,h⟩ :=
    estimates_from_data hN hq
  obtain ⟨c,ball⟩ := exists_ball
  refine ⟨D,r,R,ρ,F,C,H,I,p,P+1,hD,hr,hR,hρ,hF,Nat.succ_pos _,hi,?_⟩
  filter_upwards [h,nearby_uniform ball.pos (L+8)] with ε hε hc
  obtain ⟨T,U,τ,a,x,d,sol,ref,_,est,w⟩ := hε
  obtain ⟨_,hw⟩ := w .rightFast
  refine ⟨T,U,τ,a,x,d,sol,w,?_⟩
  intro ξ smooth loop mass strict div
  have hq' := pow_le_pow_of_le_one hc.1.le hc.2.1 hq
  have hP := pow_le_of_le_one hc.1.le hc.2.1 (Nat.succ_ne_zero P)
  change ε^(P+1) ≤ ε at hP
  exact arrival_of_strict hN hw.reference.ready hc.2.1 ball
    (by linarith only [hc.1,hc.2.2,hq',sq_nonneg ε])
    (by linarith only [hc.2.2,hP,sq_nonneg ε]) ref (est.raise hc.1 hc.2.1)
    hF.le smooth loop mass strict div

end MHDFourCusp.MHD.CartesianEnergy.Solenoidal
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.arrival_of_strict
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.regular_unbounded
