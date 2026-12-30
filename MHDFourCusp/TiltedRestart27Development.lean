import MHDFourCusp.TiltedRestart27TraceLimit

/-!
# A physical classical development for a limit of Cauchy traces

The construction uses all approximating developments, on precisely
their common regular region. The solution field and its first
derivative converge to the same physical limit. Its trace is the
actual target datum and the divergence constraint is inherited there
and at every positive interior time.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary
open scoped ContDiff

variable {T : ℝ → ℝ} {ε D r B m L F c : ℝ} {n N p q : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {η : Space → State} {ξ : ℕ → Space → State}
  {d : ∀ i : ℕ, Development (perturbedProblem ε (ξ i))}

theorem equation {f : ℕ → Divergence.Field} {u : Divergence.Field} {z : Point}
    (hs : u z ∈ Ω)
    (hv : Tendsto (fun i => f i z) along (𝓝 (u z)))
    (hd : Tendsto (fun i => fderiv ℝ (f i) z) along (𝓝 (fderiv ℝ u z)))
    (eq : ∀ i, Cartesian.equation longitudinal transverse (f i) z) :
    Cartesian.equation longitudinal transverse u z := by
  have derivative (j : Cartesian.Index 2) :=
    ((ContinuousLinearMap.apply ℝ State (Cartesian.e j)).continuous.tendsto _).comp hd
  have mult : Continuous (fun w : (State →L[ℝ] State) × State => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have prod (j : Fin 3) := (mult.tendsto _).comp
    (((symbol_smooth j hs).continuousAt.tendsto.comp hv).prodMk_nhds (derivative (some j)))
  have lim := ((derivative none).add (prod 0)).add ((prod 1).add (prod 2))
  have zero (i : ℕ) := eq i
  simp only [Cartesian.equation,Fin.sum_univ_two,longitudinal,transverse] at zero ⊢
  refine tendsto_nhds_unique lim ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (zero i).symm)

theorem classical_limit (h : Ready ε 1 D r C T U τ a x)
    (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hL : 0 ≤ L)
    (ref : Reference N ε B m L n T U τ x) (hN : 5 ≤ N)
    (arr : ∀ i, Arrival N q F p T U (d i))
    (initial : ∀ z, Tendsto (fun i => ξ i z) atTop (𝓝 (η z)))
    (zero : ∀ z, Divergence.datumDiv η z = 0) :
    ∃ v : Development (perturbedProblem ε η),
      Greatest v ∧ v.dom = unionDom (perturbedProblem ε η) ∧ lowerDomain T ε ⊆ v.dom ∧
      ∀ z ∈ lowerDomain T ε, MaterialPath.physicalDiv v z = 0 ∧
        v.sol z ∈ Metric.closedBall rest c ∧
        Tendsto (fun i => (d i).sol z) along (𝓝 (v.sol z)) ∧
        (0 < clock z → Tendsto (fun i => fderiv ℝ (d i).sol z) along
          (𝓝 (fderiv ℝ v.sol z))) := by
  let R := lowered T (ε^50/2)
  let A := lowerDomain T ε
  let f := fun i => (d i).sol
  let u := value f
  have hp := h.formation.endpoints.separation.positive
  have graph := ref.graphs _ ⟨le_rfl,(half_lt_self (pow_pos hp 50)).le⟩
  have positive (y : ℝ) : 0 < R y := (div_pos
    (div_pos Family.rightFast.τ_pos (by norm_num)) hp).trans_le (graph.lower y)
  have hr : Cauchy.Admissible (fun x _ => R x) := by
    refine ⟨fun y _ => positive y,?_,?_⟩
    · intro i z
      exact congrArg (fun p : PlaneFlow.Point => R p.2) (planeProj_shift i z)
    intro z w
    have hx : |axis z - axis w| ≤ dist z w := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist z w (some 0)
    exact (graph.slope (axis z) (axis w)).trans
      (by linarith only [hx,dist_nonneg (x := z) (y := w)])
  have limit := on_roof h he ball hc hL ref hN arr
  have inside (z : Point) (hz : clock z = 0) : z ∈ A := ⟨hz.ge,hz.trans_lt (positive _)⟩
  have values (z) (hz : z ∈ A) : u z ∈ Metric.closedBall rest c := by
    let O := {y | clock y < R (axis y)}
    have ho : IsOpen O :=
      isOpen_lt clock.continuous (graph.smooth.continuous.comp axis.continuous)
    have sub : future ∩ O ⊆ A := fun y hy => ⟨(show 0 < clock y from hy.1).le,hy.2⟩
    have hcont : ContinuousWithinAt u (future ∩ O) z :=
      (limit z hz).1.continuousWithinAt.mono (fun _ hy => (sub hy).1)
    rw [Metric.mem_closedBall]
    refine ContinuousWithinAt.closure_le (dense_positive ho ⟨hz.1,hz.2⟩)
      (hcont.dist continuousWithinAt_const) continuousWithinAt_const ?_
    intro y hy
    exact le_of_tendsto (((limit y (sub hy)).2.1).dist tendsto_const_nhds)
      (Eventually.of_forall fun i => Metric.mem_closedBall.mp
        (state_range h hc ref (by omega) arr i y (sub hy) hy.1))
  have trace (z : Point) (hz : clock z = 0) : u z = (perturbedProblem ε η).g z := by
    rw [problem_datum]
    refine tendsto_nhds_unique (limit z (inside z hz)).2.1 ?_
    refine ((tendsto_const_nhds (x := data ε (axis z))).add
      ((initial (Cartesian.spaceProj 2 z)).mono_left finer)).congr' ?_
    exact Eventually.of_forall fun i =>
      ((d i).trace _ hz |>.trans (problem_datum _ _ _)).symm
  have shift (i : Fin 2) (z : Point) (hz : z ∈ A) : u (Cauchy.shift i z) = u z := by
    unfold u value
    exact congrArg (limUnder along)
      (funext fun j => (d j).shift i z ((arr j).inside hz))
  let piece : Development (perturbedProblem ε η) := {
    dom := openRoof R
    sol := u
    nonneg := fun _ hz => hz.1
    relative := hr.relative
    initial := inside
    segment := by
      intro z hz s hs
      simp only [openRoof,Cauchy.under,mem_setOf_eq,Cauchy.top,vertical,
        FullAtlas.time_event,FullAtlas.long_event]
      exact ⟨hs.1,hs.2.trans_lt hz.2⟩
    periodic := by
      intro i z
      change Cauchy.shift i z ∈ Cauchy.under (fun x _ => R x) ↔ _
      simp only [openRoof,plane_under,planeProj_shift]
    shift := shift
    safe := fun z hz => (ball.safe _ (values z hz)).1
    trace := trace
    smooth := fun z hz => (limit z hz).1
    solves := fun z hz ht => equation (f := f) (u := u) (z := z) (ball.safe _ (values z hz)).1
      (limit z hz).2.1 ((limit z hz).2.2 ht)
      (fun i => (d i).solves z ((arr i).inside hz) ht)
    complete := complete_below_graph (Cauchy.top (fun x _ => R x)) (by norm_num : (0:ℝ) < 7/4)
      (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num) hr.slope
      (fun _ h₀ ht => ball.speed ε η _ (values _ ⟨h₀,ht⟩)) }
  obtain ⟨v,vg,vu,-⟩ := Cauchy.maximal domain_open (Subset.refl Ω) piece
  obtain ⟨incl,same⟩ := vg piece
  refine ⟨v,vg,vu,incl,?_⟩
  intro z hz
  have point : v.sol z = u z := same hz
  have deriv (ht : 0 < clock z) :
      Tendsto (fun i => fderiv ℝ (d i).sol z) along (𝓝 (fderiv ℝ v.sol z)) := by
    have e : v.sol =ᶠ[𝓝 z] u := eventually_of_mem (piece.nhds_of_pos hz ht) fun _ hy => same hy
    rw [e.fderiv_eq]
    exact (limit z hz).2.2 ht
  refine ⟨?_,by rw [point]; exact values z hz,by rw [point]; exact (limit z hz).2.1,deriv⟩
  rcases (show 0 ≤ clock z from hz.1).eq_or_lt with h₀|ht
  · rw [MaterialPath.initial_at v h₀.symm,MaterialPath.initial_divergence_eq v,unwrap]
    exact zero _
  rw [MaterialPath.physicalDiv_eq v (incl hz) ht,
    ← Divergence.magneticTrace_eq (((v.smooth z (incl hz)).contDiffAt
      (world_nhds ht)).differentiableAt le_rfl)]
  refine tendsto_nhds_unique ((Divergence.magneticTrace.continuous.tendsto _).comp (deriv ht)) ?_
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  exact ((Divergence.magneticTrace_eq
    (((arr i).regular z hz ht).differentiableAt (by simp))).trans ((arr i).divB hz ht)).symm

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.classical_limit
