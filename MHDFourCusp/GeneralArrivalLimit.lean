import MHDFourCusp.GeneralArrivalWords

/-!
# Common trace limit and finite regularity on the buffered region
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
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
open CartesianEnergy.FiniteLimit (lowerDomain trace_box future along value words_regular finite_sub)
open PressureWord (step)
open PressureWord.Ordinary (all uniform_words)
variable {η : ℕ → Space → State} {S : Set State}
  {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}

theorem trace_limit (ref : General.Reference N n β φ ε B L d τ G T U)
    (arr : ∀ i, Arrival N q ε F p β φ (η i) c G U (u i)) (hL : 0 ≤ L)
    (safe : Metric.closedBall (background β) c ⊆ Ω) (hN : 5 ≤ N) (hG : Continuous G) :
    let f := fun i => (u i).sol
    ∀ z ∈ lowerDomain G ε, ContDiffWithinAt ℝ 1 (value f) (world 2) z ∧
      Tendsto (fun i => f i z) along (𝓝 (value f z)) ∧
      (0 < clock z → Tendsto (fun i => fderiv ℝ (f i) z) along (𝓝 (fderiv ℝ (value f) z))) := by
  intro f z hz
  obtain ⟨H,hH,high⟩ := uniform_jets ref arr hL safe (by omega)
  have hb (i : ℕ) (y : Point) (hy : y ∈ lowerDomain G ε) (ht : 0 < clock y) :
      ‖f i y‖ ≤ 16*H ∧ ‖fderiv ℝ (f i) y‖ ≤ 16*H ∧
        ‖fderiv ℝ (fderiv ℝ (f i)) y‖ ≤ 16*H := by
    have sm := (arr i).smooth y hy ht
    have fee := high i y hy ht
    exact ⟨(show ‖f i y‖ ≤ H from fee [] (by simp; omega)).trans (by linarith only [hH]),
      (FiniteLimit.one_bound hH sm (fun α ha => fee α (by omega))).trans (by linarith only [hH]),
      FiniteLimit.two_bound hH sm (fun α ha => fee α (by omega))⟩
  have above : ∀ᶠ y in 𝓝 z, clock y < G (axis y)-ε^50/2 :=
    clock.continuous.continuousAt.eventually_lt
      ((hG.comp axis.continuous).sub continuous_const).continuousAt hz.2
  obtain ⟨ρ,hρ,safe⟩ := Metric.mem_nhds_iff.mp above
  let O := Metric.ball z ρ
  have sub : world 2 ∩ O ⊆ lowerDomain G ε := fun _ hy => ⟨hy.1,safe hy.2⟩
  have sub' : future ∩ O ⊆ lowerDomain G ε := fun y hy => sub ⟨(show 0 < clock y from hy.1).le,hy.2⟩
  obtain ⟨reg,lim,der⟩ := trace_box (O := O) (f := f) Metric.isOpen_ball (convex_ball z ρ)
    (fun i y hy => ((u i).smooth y ((arr i).inside (sub hy))).mono inter_subset_left)
    (fun i y hy => (arr i).smooth y (sub' hy) hy.1) (by positivity : 0 ≤ 16*H)
    (fun i y hy => hb i y (sub' hy) hy.1)
  have hzo : z ∈ O := Metric.mem_ball_self hρ
  exact ⟨(contDiffWithinAt_inter (Metric.ball_mem_nhds z hρ)).mp
    (reg z ⟨hz.1,hzo⟩),lim z ⟨hz.1,hzo⟩,fun ht => der z ⟨ht,hzo⟩⟩


theorem high_limit (ref : General.Reference N n β φ ε B L d τ G T U)
    (arr : ∀ i, Arrival N q ε F p β φ (η i) c G U (u i)) (hL : 0 ≤ L)
    (safe : Metric.closedBall (background β) c ⊆ Ω) (hG : Continuous G) (hk : k+4 ≤ N)
    {V : Field}
    (lim : ∀ z ∈ lowerDomain G ε, Tendsto (fun i => (u i).sol z) along (𝓝 (V z))) :
    ∀ z ∈ lowerDomain G ε, 0 < clock z →
      ContDiffAt ℝ k V z ∧
      (∀ α : PressureWord.Word, α.length ≤ k →
        Tendsto (fun i => PressureWord.jet α (u i).sol z) along (𝓝 (PressureWord.jet α V z))) ∧
      ∀ j ≤ k, ∀ β : Word j, ‖spaceJet β (V-planeLift U) z‖ ≤ ε^q/2 := by
  obtain ⟨H,hH,hb⟩ := uniform_jets ref arr hL safe (by omega)
  let f := fun i => (u i).sol
  intro z hz ht
  have above : ∀ᶠ y in 𝓝 z, clock y < G (axis y)-ε^50/2 :=
    clock.continuous.continuousAt.eventually_lt
      ((hG.comp axis.continuous).sub continuous_const).continuousAt hz.2
  have room := above.and (clock.continuous.continuousAt.eventually (lt_mem_nhds ht))
  obtain ⟨ρ,hρ,safe⟩ := Metric.mem_nhds_iff.mp room
  let O := Metric.ball z ρ
  have sub : O ⊆ lowerDomain G ε := fun _ hy => ⟨le_of_lt (safe hy).2,(safe hy).1⟩
  have hzo : z ∈ O := Metric.mem_ball_self hρ
  have zg : V =ᶠ[𝓝 z] value f :=
    eventually_of_mem (Metric.ball_mem_nhds z hρ) fun y hy => (lim y (sub hy)).limUnder_eq.symm
  obtain ⟨regular,derivatives⟩ := words_regular (f := f) (n := k) hH (convex_ball z ρ)
    (Eventually.of_forall fun i y hy =>
      ⟨(arr i).smooth y (sub hy) (safe hy).2,
        fun α hα => hb i y (sub hy) (safe hy).2 α (by omega)⟩)
  have reg := (regular.contDiffAt (Metric.ball_mem_nhds z hρ)).congr_of_eventuallyEq zg
  have high (α : PressureWord.Word) (hα : α.length ≤ k) :
      Tendsto (fun i => PressureWord.jet α (u i).sol z) along (𝓝 (PressureWord.jet α V z)) := by
    rw [(PressureWord.jet_congr zg α).eq_of_nhds]
    exact derivatives z (mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds z hρ)) α hα
  refine ⟨reg,high,?_⟩
  intro j hj β
  let α := (List.ofFn β).map some
  have hα : α.length ≤ k := by simpa [α]
  have hy : PlaneFlow.Below (lowered G (ε^50/2)) (planeProj z) := hz
  have sm := (physical ref.regular (ref.present _ (below_closed hy))).1
  rw [spaceJet,finite_sub _ (reg.of_le (by exact_mod_cast hα)) (sm.of_le
    (WithTop.coe_le_coe.mpr (le_top (a := (α.length : ℕ∞)))))]
  refine le_of_tendsto ((high α hα).sub tendsto_const_nhds).norm
    (Eventually.of_forall fun i => ?_)
  have e := (arr i).comparison _ hz ht j (by omega) β
  rw [spaceJet,JetEstimate.jet_sub ((arr i).smooth _ hz ht) sm] at e
  exact e

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.trace_limit
#print axioms MHDFourCusp.MHD.General.Comparison.high_limit
