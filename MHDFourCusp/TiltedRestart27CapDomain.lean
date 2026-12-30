import MHDFourCusp.TiltedRestart27PatchLimit

/-!
# Joining a limit subgraph to the greatest classical development

The contact time is allowed to depend on the angle. The same physical
field, determined by the same filter at every point, is used for all
extensions. We recover the magnetic constraint by transport on the new
piece, where two derivatives are available at every positive time.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary
open PressureWord (jet)
open scoped ContDiff

variable {T : ℝ → ℝ} {ε D r B m L F c : ℝ} {n N p q : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {η : Space → State} {ξ : ℕ → Space → State}
  {d : ∀ i : ℕ, Development (perturbedProblem ε (ξ i))}
  {v : Development (perturbedProblem ε η)}

theorem cap_include_order {K : ℕ} (hK : 2 ≤ K) (hle : K ≤ 11) (h : Ready ε 1 D r C T U τ a x)
    (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hL : 0 ≤ L)
    (ref : Reference N ε B m L n T U τ x) (hN : 15 ≤ N)
    (arr : ∀ i, Arrival N q F p T U (d i))
    (zero : ∀ z, Divergence.datumDiv η z = 0)
    (vg : Greatest v)
    (old : ∀ z ∈ lowerDomain T ε, v.sol z ∈ Metric.closedBall rest c ∧
      Tendsto (fun i => (d i).sol z) along (𝓝 (v.sol z)))
    {W : Cauchy.Height} (top : Cauchy.Admissible W)
    (patch : ∀ z ∈ Cauchy.under W, lowered T (ε^50/2) (axis z) ≤ clock z →
      ∃ δ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ᶠ i in along, ∀ p ∈ Metric.ball z δ, p ∈ (d i).dom ∧
      ContDiffAt ℝ ∞ (d i).sol p ∧ (d i).sol p ∈ Metric.closedBall rest c ∧
      ∀ α : PressureWord.Word, α.length ≤ K+1 → ‖jet α (d i).sol p‖ ≤ H) :
    Cauchy.under W ⊆ v.dom ∧ ∀ z ∈ Cauchy.under W,
      MaterialPath.physicalDiv v z = 0 ∧ v.sol z ∈ Metric.closedBall rest c ∧
      Tendsto (fun i => (d i).sol z) along (𝓝 (v.sol z)) ∧
      (0 < clock z → ContDiffAt ℝ (↑K : WithTop ℕ∞) v.sol z ∧
        Tendsto (fun i => fderiv ℝ (d i).sol z) along (𝓝 (fderiv ℝ v.sol z)) ∧
        ∀ α : PressureWord.Word, α.length ≤ K →
          Tendsto (fun i => jet α (d i).sol z) along (𝓝 (jet α v.sol z))) := by
  have two : (2 : WithTop ℕ∞) ≤ (↑K : WithTop ℕ∞) := by exact_mod_cast hK
  let A := Cauchy.under W
  let f := fun i => (d i).sol
  let u := value f
  obtain ⟨H,hH,estimate⟩ := arrival_words h he ball hc hL ref (by omega) arr
  have full (z : Point) (hz : z ∈ A) (ht : 0 < clock z) :
      (∀ᶠ i in along, z ∈ (d i).dom) ∧ u z ∈ Metric.closedBall rest c ∧
      ContDiffAt ℝ (↑K : WithTop ℕ∞) u z ∧ Tendsto (fun i => f i z) along (𝓝 (u z)) ∧
      Tendsto (fun i => fderiv ℝ (f i) z) along (𝓝 (fderiv ℝ u z)) ∧
      ∀ α : PressureWord.Word, α.length ≤ K →
        Tendsto (fun i => jet α (f i) z) along (𝓝 (jet α u z)) := by
    rcases lt_or_ge (clock z) (lowered T (ε^50/2) (axis z)) with live|late
    · have above : ∀ᶠ y in 𝓝 z, clock y < T (axis y)-ε^50/2 :=
        clock.continuous.continuousAt.eventually_lt
          ((h.tops.smooth.continuous.comp axis.continuous).sub continuous_const).continuousAt live
      obtain ⟨δ,hδ,nb⟩ := Metric.mem_nhds_iff.mp
        (above.and (clock.continuous.continuousAt.eventually (lt_mem_nhds ht)))
      apply patch_limit_order (d := d) hK hδ hH
      refine Eventually.of_forall fun i y hy => ?_
      have pos : 0 < clock y := (nb hy).2
      have mem : y ∈ lowerDomain T ε := ⟨pos.le,(nb hy).1⟩
      exact ⟨(arr i).inside mem,(arr i).regular y mem pos,
        state_range h hc ref (by omega) arr i y mem pos,
        fun α hα => estimate i y mem pos α (by omega)⟩
    obtain ⟨δ,hδ,H',hH',upper⟩ := patch z hz late
    exact patch_limit_order hK hδ hH' upper
  have hp := h.formation.endpoints.separation.positive
  have graph := ref.graphs _ ⟨le_rfl,(half_lt_self (pow_pos hp 50)).le⟩
  have initial (z : Point) (ht : clock z = 0) : z ∈ lowerDomain T ε := by
    have pos := (div_pos (div_pos Family.rightFast.τ_pos (by norm_num)) hp).trans_le
      (graph.lower (axis z))
    exact ⟨ht.ge,ht.trans_lt pos⟩
  have basic (z : Point) (hz : z ∈ A) :
      (∀ᶠ i in along, z ∈ (d i).dom) ∧ u z ∈ Metric.closedBall rest c ∧
      Tendsto (fun i => f i z) along (𝓝 (u z)) ∧ ContDiffWithinAt ℝ 1 u (world 2) z := by
    rcases (show 0 ≤ clock z from hz.1).eq_or_lt with e|ht
    · have mem := initial z e.symm
      obtain ⟨regular,lim,_⟩ := on_roof h he ball hc hL ref (by omega) arr z mem
      have eq : u z = v.sol z := (old z mem).2.limUnder_eq
      exact ⟨Eventually.of_forall (fun i => (arr i).inside mem),
        by rw [eq]; exact (old z mem).1,lim,regular⟩
    obtain ⟨hit,safe,reg,lim,_⟩ := full z hz ht
    exact ⟨hit,safe,lim,(reg.of_le (le_trans (by decide : (1 : WithTop ℕ∞) ≤ 2) two)).contDiffWithinAt⟩
  have periodic (i : Fin 2) (z : Point) : Cauchy.shift i z ∈ A ↔ z ∈ A := by
    simp only [A,Cauchy.under,mem_setOf_eq,Cauchy.shift_time,top.periodic]
  have shift (i : Fin 2) (z : Point) (hz : z ∈ A) : u (Cauchy.shift i z) = u z := by
    refine tendsto_nhds_unique (basic _ ((periodic i z).mpr hz)).2.2.1 ?_
    exact (basic z hz).2.2.1.congr' ((basic z hz).1.mono fun j hj => ((d j).shift i z hj).symm)
  let piece : Development (perturbedProblem ε η) := {
    dom := A
    sol := u
    nonneg := fun _ hz => hz.1
    relative := top.relative
    initial := fun _ ht => ⟨ht.ge,ht.trans_lt (top.positive _ _)⟩
    segment := by
      intro z hz s hs
      simp only [A,Cauchy.under,mem_setOf_eq,Cauchy.top,vertical,
        FullAtlas.time_event,FullAtlas.long_event,FullAtlas.transverse_event]
      exact ⟨hs.1,hs.2.trans_lt hz.2⟩
    periodic := periodic
    shift := shift
    safe := fun _ hz => (ball.safe _ (basic _ hz).2.1).1
    trace := fun z ht => ((old z (initial z ht)).2.limUnder_eq).trans (v.trace z ht)
    smooth := fun z hz => (basic z hz).2.2.2
    solves := by
      intro z hz ht
      obtain ⟨hit,range,_,lim,der,_⟩ := full z hz ht
      exact equation_eventually (f := f) (u := u) (z := z) (ball.safe _ range).1
        lim der (hit.mono fun i hi => (d i).solves z hi ht)
    complete := complete_below_graph (Cauchy.top W) (by norm_num : (0:ℝ) < 7/4)
      (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num) top.slope
      (fun _ h₀ ht => ball.speed ε η _ (basic _ ⟨h₀,ht⟩).2.1) }
  have twice : MaterialPath.InteriorC2 piece :=
    fun z hz ht => (full z hz ht).2.2.1.of_le two
  have div := MaterialPath.constraint_from_perturbation piece (Subset.refl _) twice
    (by rw [unwrap]; exact zero)
  obtain ⟨incl,same⟩ := vg piece
  refine ⟨incl,?_⟩
  intro z hz
  have val : v.sol z = u z := same hz
  have germ (ht : 0 < clock z) : v.sol =ᶠ[𝓝 z] u :=
    eventually_of_mem (piece.nhds_of_pos hz ht) fun _ hy => same hy
  refine ⟨?_,by rw [val]; exact (basic z hz).2.1,by rw [val]; exact (basic z hz).2.2.1,?_⟩
  · rcases (show 0 ≤ clock z from hz.1).eq_or_lt with e|ht
    · rw [MaterialPath.initial_at v e.symm,MaterialPath.initial_divergence_eq v,unwrap]
      exact zero _
    have eq : v.sol =ᶠ[𝓝 z] piece.sol := germ ht
    have d0 := div z hz
    rw [MaterialPath.physicalDiv_eq piece hz ht,Divergence.divB_eq
      ((twice z hz ht).differentiableAt (by decide))] at d0
    rw [MaterialPath.physicalDiv_eq v (incl hz) ht,Divergence.divB_eq
      ((((v.smooth z (incl hz)).contDiffAt (world_nhds ht))).differentiableAt le_rfl)]
    simp only [Divergence.spatial,eq.fderiv_eq (𝕜 := ℝ)]
    exact d0
  intro ht
  obtain ⟨_,_,reg,_,der,words⟩ := full z hz ht
  refine ⟨reg.congr_of_eventuallyEq (germ ht),?_,?_⟩
  · rw [(germ ht).fderiv_eq (𝕜 := ℝ)]
    exact der
  intro α hα
  rw [(PressureWord.jet_congr (germ ht) α).eq_of_nhds]
  exact words α hα

theorem cap_include (h : Ready ε 1 D r C T U τ a x)
    (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hL : 0 ≤ L)
    (ref : Reference N ε B m L n T U τ x) (hN : 15 ≤ N)
    (arr : ∀ i, Arrival N q F p T U (d i))
    (zero : ∀ z, Divergence.datumDiv η z = 0)
    (vg : Greatest v)
    (old : ∀ z ∈ lowerDomain T ε, v.sol z ∈ Metric.closedBall rest c ∧
      Tendsto (fun i => (d i).sol z) along (𝓝 (v.sol z)))
    {W : Cauchy.Height} (top : Cauchy.Admissible W)
    (patch : ∀ z ∈ Cauchy.under W, lowered T (ε^50/2) (axis z) ≤ clock z →
      ∃ δ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ᶠ i in along, ∀ p ∈ Metric.ball z δ, p ∈ (d i).dom ∧
      ContDiffAt ℝ ∞ (d i).sol p ∧ (d i).sol p ∈ Metric.closedBall rest c ∧
      ∀ α : PressureWord.Word, α.length ≤ 12 → ‖jet α (d i).sol p‖ ≤ H) :
    Cauchy.under W ⊆ v.dom ∧ ∀ z ∈ Cauchy.under W,
      MaterialPath.physicalDiv v z = 0 ∧ v.sol z ∈ Metric.closedBall rest c ∧
      Tendsto (fun i => (d i).sol z) along (𝓝 (v.sol z)) ∧
      (0 < clock z → ContDiffAt ℝ 11 v.sol z ∧
        Tendsto (fun i => fderiv ℝ (d i).sol z) along (𝓝 (fderiv ℝ v.sol z)) ∧
        ∀ α : PressureWord.Word, α.length ≤ 11 →
          Tendsto (fun i => jet α (d i).sol z) along (𝓝 (jet α v.sol z))) :=
  cap_include_order (K := 11) (by decide) (by decide) h he ball hc hL ref hN arr zero vg old top patch

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.cap_include
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.cap_include_order
