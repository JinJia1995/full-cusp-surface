import MHDFourCusp.TiltedRestart27UniformArrival
import MHDFourCusp.FirstRestart
import MHDFourCusp.FirstStability

/-!
# A complete regular slab for the original perturbed Cauchy problem

Only the scalar estimates use a clock centered at the first plane time.
The three-dimensional perturbation is not assumed to have compact support.
The development is identified with every greatest development for these
same data.
-/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 9300
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

open FullBoundary Solenoidal

theorem roof_shift (hp : 0 < ε) (flat : ∃ A b, ∀ y, A ≤ |y| → T y = b)
    (gs : OnGraph ε B m n T U τ x) (hs : ε^50/2 < s) (hs' : s ≤ ε^50) :
    Roof ε T (lowered T s) := by
  have gr := gs.graphs _ ⟨hs.le,hs'⟩
  obtain ⟨D,b,hD⟩ := flat
  exact ⟨down hp gs hs hs',gr.smooth,fun y => (div_pos
      (div_pos Family.rightFast.τ_pos (by norm_num)) hp).trans_le (gr.lower y),
    D,b-s,fun y hy => congrArg (· - s) (hD y hy.le)⟩

theorem shifted_inside (hp : 0 < ε) (flat : ∃ A b, ∀ y, A ≤ |y| → T y = b)
    (g : Reference N ε B m L n T U τ x) {z} (hz : z ∈ openRoof (lowered T (ε^50/2))) :
    ∃ R, Roof ε T R ∧ z ∈ openRoof R := by
  have hj : ε^50/2 < T (axis z)-clock z := by
    have he : clock z < T (axis z)-ε^50/2 := hz.2
    linarith
  have ho := lt_min (half_lt_self (pow_pos hp 50)) hj
  obtain ⟨u,hu,hm⟩ := exists_between ho
  exact ⟨_,roof_shift hp flat g.toOnGraph hu (hm.le.trans (min_le_left _ _)),
    hz.1,show clock z < T (axis z)-u from by linarith only [hm.trans_le (min_le_right _ _)]⟩

theorem arrival_of_strict (hN : 6 ≤ N) (hp : 0 < ε) (h : Regular T U ε) (upper : ∀ y, T y < horizon/ε)
    (flat : ∃ A b, ∀ y, A ≤ |y| → T y = b) (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hc' : 8*ε^P+L*ε ≤ c)
    (ref : Reference N ε B m L n T U τ x) (est : ComparisonFromData N q ε F p P T U)
    (hF : 0 ≤ F) (smooth : ContDiff ℝ ∞ ξ) (loop : GraphStep.Periods ξ)
    (mass : IntegrableOn (datumDensity N ξ) cylinder) (strict : datumEnergy N ξ < ε^(2*P))
    (div : ∀ z, Divergence.datumDiv ξ z = 0) :
    ∃ d : Development (perturbedProblem ε ξ), Arrival N q F p T U d := by
  have reach {R : ℝ → ℝ} (hr : Roof ε T R) (H : ℝ) {δ : ℝ} (hδ : 0 < δ) :
      ∃ (η : Space → State) (V : Field),
        Prefix R 1 (datum ε η) V ∧ (∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) ∧
        (∀ y : Space, |y 0| ≤ H → η y = ξ y) ∧
        (∀ s ∈ Icc (0:ℝ) 1, IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder ∧
          energy R s (raw N (V-planeLift U)) ≤ F*(ε^p)⁻¹*(datumEnergy N ξ+δ)) ∧
        ∀ s ∈ Icc (0:ℝ) 1, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
          ‖spaceJet α (V-planeLift U) (push R (event s z))‖ ≤ ε^q/2 := by
    obtain ⟨η,loc,small,_,same,limit⟩ := trim_strict smooth loop div mass strict H hδ
    obtain ⟨V,v,vs,paid,low⟩ := reach_roof hN hp h upper hr he ball.safe hc hc' ref est loc small
    refine ⟨η,V,v,vs,same,?_,low⟩
    intro s hs
    exact ⟨(paid s hs).1,(paid s hs).2.trans (mul_le_mul_of_nonneg_left limit (by positivity))⟩
  have finite {R : ℝ → ℝ} (hr : Roof ε T R) (H : ℝ) :
      ∃ (η : Space → State) (V : Field),
        Prefix R 1 (datum ε η) V ∧ (∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) ∧
        ∀ y : Space, |y 0| ≤ H → η y = ξ y := by
    obtain ⟨η,V,v,vs,same,_⟩ := reach hr H zero_lt_one
    exact ⟨η,V,v,vs,same⟩
  have hr := roof_shift hp flat ref.toOnGraph (half_lt_self (pow_pos hp 50)) le_rfl
  obtain ⟨f,_⟩ := sew hr ball (finite hr)
  obtain ⟨d,hd,hu,-⟩ := Cauchy.maximal domain_open (Subset.refl Ω) f
  have point (z) (hz : z ∈ openRoof (lowered T (ε^50/2))) :
      z ∈ d.dom ∧ MaterialPath.physicalDiv d z = 0 ∧ d.sol z ∈ MHD.oblique ∧
      (0 < clock z → ContDiffAt ℝ ∞ d.sol z ∧
        ∀ k, k+3 ≤ N → ∀ α : Word k, ‖spaceJet α (d.sol-planeLift U) z‖ ≤ ε^q/2) := by
    obtain ⟨R,hR,hy⟩ := shifted_inside hp flat ref hz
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
    (ref_smooth hp h hR.toInterior (right_mem_Icc.mpr zero_le_one))
  refine cut_exhaustion hR hs cont ?_
  intro H δ hδ
  obtain ⟨η,V,v,vs,same,paid,_⟩ := reach hR H hδ
  exact ⟨V,fun z hz ht room => germs z hz ht H room η V v vs same,
    paid s (Ioo_subset_Icc_self hs)⟩

theorem complete_reference (hN : 6 ≤ N) (hq : 2 ≤ q) (hr : 0 < r) :
    ∃ (F : ℝ) (p P : ℕ), 0 < F ∧ 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {V}, Regular (fun _ => τ Family.rightFast) V ε →
      ∀ ξ : Space → State, (ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) → SmallData N P ε ξ →
      (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p (fun _ => τ Family.rightFast) V u := by
  obtain ⟨B,m,L,n,_,_,_,hg⟩ := Horizontal.flat_reference N hr
  obtain ⟨F,p,P,hF,hh⟩ := comparison_flat hN hq hr
  obtain ⟨c,ball⟩ := exists_ball
  refine ⟨F,p,P+2,hF,by omega,?_⟩
  filter_upwards [hh,hg,nearby_uniform ball.pos (L+8),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
      with ε he h₁ hc lt D C T U τ a x h V v ξ smooth small div
  have est : ComparisonFromData N q ε F p P (fun _ => τ Family.rightFast) V := he h v
  have hq' := pow_le_pow_of_le_one hc.1.le hc.2.1 hq
  have hP : ε^(P+1) ≤ ε := pow_le_of_le_one hc.1.le hc.2.1 (Nat.succ_ne_zero P)
  have gap : ε^(2*(P+2)) < ε^(2*(P+1)) := by
    rw [show 2*(P+2) = 2*(P+1)+2 by omega,pow_add]
    have he2 : ε^2 < 1 := by
      rw [sq]
      exact (mul_lt_of_lt_one_right hc.1 (show ε < 1 from lt)).trans lt
    exact mul_lt_of_lt_one_right (pow_pos hc.1 _) he2
  exact arrival_of_strict hN hc.1 v (fun _ => Horizontal.cap h)
    ⟨0,_,fun _ _ => rfl⟩ hc.2.1 ball
    (by linarith only [hc.1,hc.2.2,hq',sq_nonneg ε])
    (by linarith only [hc.2.2,hP,sq_nonneg ε]) (h₁ h v) (est.raise hc.1 hc.2.1)
    hF.le smooth.1 smooth.2 small.1 (small.2.trans_lt gap) div

end MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.complete_reference
