import MHDFourCusp.TiltedRestart27WordLimit
import MHDFourCusp.TiltedRestart27Development

/-!
# Higher derivatives of the actual Sobolev development on its regular subgraph

One additional full jet yields compactness through the desired order.
Every estimate here is on the same solution that was obtained as the
first-derivative limit, with no fresh choice of a development.
-/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary
open PressureWord (jet step)
open scoped ContDiff

variable {T : ℝ → ℝ} {ε D r B m L F c : ℝ} {n N p q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {η : Space → State} {ξ : ℕ → Space → State} {v : Development (perturbedProblem ε η)}
  {d : ∀ i : ℕ, Development (perturbedProblem ε (ξ i))}

theorem finite_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Point → E} {z : Point} (α : PressureWord.Word)
    (hf : ContDiffAt ℝ α.length f z) (hg : ContDiffAt ℝ α.length g z) :
    jet α (f-g) z = jet α f z - jet α g z := by
  induction α generalizing f g with
  | nil => rfl
  | cons i α ih =>
    rw [List.length_cons,Nat.cast_succ] at hf hg
    have le : (1 : WithTop ℕ∞) ≤ α.length + 1 := by
      exact le_add_self
    have eq : step i (f-g) =ᶠ[𝓝 z] step i f - step i g := by
      filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y hy hz
      exact DFunLike.congr_fun
        (((hy.differentiableAt le).hasFDerivAt.sub
          (hz.differentiableAt le).hasFDerivAt).fderiv) _
    rw [PressureWord.jet_cons,(PressureWord.jet_congr eq α).eq_of_nhds,PressureWord.jet_cons,
      PressureWord.jet_cons]
    exact ih ((hf.fderiv_right le_rfl).clm_apply contDiffAt_const)
      ((hg.fderiv_right le_rfl).clm_apply contDiffAt_const)

theorem on_interior (h : Ready ε 1 D r C T U τ a x)
    (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hL : 0 ≤ L)
    (ref : Reference N ε B m L n T U τ x) (hk : k+4 ≤ N)
    (arr : ∀ i, Arrival N q F p T U (d i))
    (lim : ∀ z ∈ lowerDomain T ε, Tendsto (fun i => (d i).sol z) along (𝓝 (v.sol z))) :
    ∀ z ∈ lowerDomain T ε, 0 < clock z →
      ContDiffAt ℝ k v.sol z ∧
      (∀ α : PressureWord.Word, α.length ≤ k →
        Tendsto (fun i => jet α (d i).sol z) along (𝓝 (jet α v.sol z))) ∧
      ∀ j ≤ k, ∀ β : Word j, ‖spaceJet β (v.sol-planeLift U) z‖ ≤ ε^q/2 := by
  obtain ⟨H,hH,hb⟩ := arrival_words h he ball hc hL ref (by omega) arr
  let f := fun i => (d i).sol
  intro z hz ht
  have above : ∀ᶠ y in 𝓝 z, clock y < T (axis y)-ε^50/2 :=
    clock.continuous.continuousAt.eventually_lt
      ((h.tops.smooth.continuous.comp axis.continuous).sub continuous_const).continuousAt hz.2
  have room := above.and (clock.continuous.continuousAt.eventually (lt_mem_nhds ht))
  obtain ⟨ρ,hρ,safe⟩ := Metric.mem_nhds_iff.mp room
  let O := Metric.ball z ρ
  have sub : O ⊆ lowerDomain T ε := fun _ hy => ⟨le_of_lt (safe hy).2,(safe hy).1⟩
  have hzo : z ∈ O := Metric.mem_ball_self hρ
  have zg : v.sol =ᶠ[𝓝 z] value f :=
    eventually_of_mem (Metric.ball_mem_nhds z hρ) fun y hy => (lim y (sub hy)).limUnder_eq.symm
  obtain ⟨regular,derivatives⟩ := words_regular (f := f) (n := k) hH (convex_ball z ρ)
    (Eventually.of_forall fun i y hy =>
      ⟨(arr i).regular y (sub hy) (safe hy).2,
        fun α hα => hb i y (sub hy) (safe hy).2 α (by omega)⟩)
  have reg := (regular.contDiffAt (Metric.ball_mem_nhds z hρ)).congr_of_eventuallyEq zg
  have high (α : PressureWord.Word) (hα : α.length ≤ k) :
      Tendsto (fun i => jet α (d i).sol z) along (𝓝 (jet α v.sol z)) := by
    rw [(PressureWord.jet_congr zg α).eq_of_nhds]
    exact derivatives z (mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds z hρ)) α hα
  refine ⟨reg,high,?_⟩
  intro j hj β
  let α := (List.ofFn β).map some
  have hα : α.length ≤ k := by simpa [α]
  have hp := h.formation.endpoints.separation.positive
  have hy : PlaneFlow.Below (lowered T (ε^50/2)) (planeProj z) := hz
  have sm := (extracted h.formation.regular (interior_point hp hy)).1
  rw [spaceJet,finite_sub _ (reg.of_le (by exact_mod_cast hα)) (sm.of_le
    (WithTop.coe_le_coe.mpr (le_top (a := (α.length : ℕ∞)))))]
  refine le_of_tendsto ((high α hα).sub tendsto_const_nhds).norm
    (Eventually.of_forall fun i => ?_)
  have e := (arr i).small _ hz ht j (by omega) β
  rw [spaceJet,JetEstimate.jet_sub ((arr i).regular _ hz ht) sm] at e
  exact e

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.on_interior
