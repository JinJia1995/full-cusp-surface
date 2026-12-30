import MHDFourCusp.TiltedChartPeriodicity

/-!
# The open-history estimates are independent of the graph representative

The substitution below preserves the right derivatives of the clock,
the integrand of every paid slice (including position jets), and the
positive-floor restart test. No agreement at the terminal time or
outside the sampled germs is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart Axis D dy)
open MaterialShrink (packed normalUnits)
open scoped ContDiff

private theorem chart_replacement {q q' : Chart} {x : Point} (e : q'.e = q.e)
    (u : q'.u = q.u) (eq : q'.Φ =ᶠ[𝓝 x] q.Φ) (hs : Smooth q x) :
    q'.graph x = q.graph x ∧ state q' =ᶠ[𝓝 x] state q ∧ Smooth q' x := by
  have graph : q'.graph =ᶠ[𝓝 x] q.graph := by
    filter_upwards [eq] with z hz
    rw [Chart.graph,Chart.graph,hz]
  have val : q'.U =ᶠ[𝓝 x] q.U := by
    filter_upwards [graph] with z hz
    rw [Chart.U,Chart.U,hz,u]
  have st : state q' =ᶠ[𝓝 x] state q := by
    filter_upwards [eq.eventuallyEq_nhds,val.eventuallyEq_nhds] with z hz hv
    simp only [state,pack,Chart.data,Chart.V,Chart.J,Chart.K,Chart.W,Chart.args,
      D,hz.fderiv_eq (𝕜 := ℝ),hv.fderiv_eq (𝕜 := ℝ),hv.eq_of_nhds,e]
  have hj : q'.J x = q.J x := congrArg (fun v : Q => v.2.1.1) st.eq_of_nhds
  have ha : q'.args x = q.args x := congrArg (fun v : Q => (v.1,v.2.1.2)) st.eq_of_nhds
  have phys : ContDiffAt ℝ ∞ q'.u (q'.graph x) := by
    rw [graph.eq_of_nhds,u]; exact hs.physical
  have φ := hs.graph.congr_of_eventuallyEq eq
  refine ⟨graph.eq_of_nhds,st,⟨phys.of_le (by decide),?_,φ.of_le (by decide),?_,?_,?_⟩,phys,φ,?_,?_⟩
  · rw [graph.eq_of_nhds,u]; exact hs.valid.physical
  · rw [hj]; exact hs.valid.positive
  · obtain ⟨c,hc⟩ := hs.valid.coordinate
    refine ⟨c,?_⟩
    filter_upwards [hc,val] with z hz hv
    rwa [e,hv]
  · rw [e,ha]; exact hs.valid.eigen
  · rw [e,ha]; exact hs.speed
  · rw [e,ha]; exact hs.vector

private theorem clock_replacement {μ ν : ℝ → ℝ} {a t c : ℝ}
    (h : Time.Clock μ a t c) (eq : EqOn ν μ (Icc a t)) :
    Time.Clock ν a t c := by
  refine ⟨h.ordered,h.rate,h.cont.congr eq,?_,?_,?_⟩
  · intro s hs
    rw [eq hs]; exact h.pos s hs
  · rw [eq (left_mem_Icc.mpr h.ordered)]; exact h.initial
  · intro s hs
    obtain ⟨d,hd,hc⟩ := h.falls s hs
    refine ⟨d,hd.congr_of_eventuallyEq ?_ (eq (Ico_subset_Icc_self hs)),hc⟩
    filter_upwards [Icc_mem_nhdsGE_of_mem hs] with x hx using eq hx

variable {a b : Strip.Point 2} {ε : ℝ}

private theorem slice_replacement {f f' : Point → Q} {φ φ' : Point → ℝ} {N : ℕ} {s E : ℝ}
    (hf : ∀ y : Icc a b, f' =ᶠ[𝓝 (atLabel s y)] f)
    (hp : ∀ y : Icc a b, φ' =ᶠ[𝓝 (atLabel s y)] φ)
    (hm : packedMin a b (Cartesian.spatial 2) Cartesian.e none f' s =
      packedMin a b (Cartesian.spatial 2) Cartesian.e none f s) :
    PaidSlice a b (Cartesian.spatial 2) Cartesian.e none f' (fun β => jet β φ') N ε E s ↔
    PaidSlice a b (Cartesian.spatial 2) Cartesian.e none f (fun β => jet β φ) N ε E s := by
  let m := packedMin a b (Cartesian.spatial 2) Cartesian.e none f s
  have same :
      (fun y : Icc a b => packed Cartesian.e none f' (fun x => (f' x).2.1.1)
        (fun β => jet β φ') ε m N (atLabel s y)) =
      (fun y : Icc a b => packed Cartesian.e none f (fun x => (f x).2.1.1)
        (fun β => jet β φ) ε m N (atLabel s y)) := by
    funext y
    apply Finset.sum_congr rfl
    intro β _
    have stateJet := (jet_congr (hf y) β).eq_of_nhds
    have positionJet := (jet_congr (hp y) β).eq_of_nhds
    simp only [← show jet β f' = Chain.mixed Cartesian.e β f' from rfl,
      (hf y).eq_of_nhds,stateJet,positionJet]
  unfold PaidSlice
  dsimp only
  rw [hm]
  unfold atLabel Divergence.dt m at same
  rw [same]

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart} {t₀ : ℝ}
  {i : Family} {g : Icc a b → ℝ} {w : Budget}

namespace Trial
variable (d : Trial u q₀ t₀ i ε g w)

/-- Replacement is local at each sampled point, not uniform up to the last time. -/
theorem replace_trial (φ : Point → ℝ)
    (germ : ∀ s ∈ Ico 0 d.T, ∀ y : Icc a b, φ =ᶠ[𝓝 (d.F (atLabel s y))] d.q.Φ) :
    ∃ e : Trial u q₀ t₀ i ε g w, e.T = d.T ∧ e.F = d.F ∧ e.q = {d.q with Φ := φ} := by
  let q' : Chart := {d.q with Φ := φ}
  have zero : (0:ℝ) ∈ Ico 0 d.T := ⟨le_rfl,d.pos⟩
  have rep (s) (hs : s ∈ Ico 0 d.T) (y : Icc a b) :=
    chart_replacement (q' := q') (q := d.q) rfl rfl (germ s hs y) (d.data s hs y).1
  have path (s) (hs : s ∈ Ico 0 d.T) (y : Icc a b) :
      Tendsto d.F (𝓝 (atLabel s y)) (𝓝 (d.F (atLabel s y))) :=
    (d.data s hs y).2.1.diff.continuousAt.tendsto
  have positions (s) (hs : s ∈ Ico 0 d.T) (y : Icc a b) :
      q'.Φ ∘ d.F =ᶠ[𝓝 (atLabel s y)] d.q.Φ ∘ d.F :=
    (germ s hs y).comp_tendsto (path s hs y)
  have fields (s) (hs : s ∈ Ico 0 d.T) (y : Icc a b) :
      state q' ∘ d.F =ᶠ[𝓝 (atLabel s y)] state d.q ∘ d.F :=
    (rep s hs y).2.1.comp_tendsto (path s hs y)
  have spacing (s) (hs : s ∈ Ico 0 d.T) (y : Icc a b) :
      q'.J (d.F (atLabel s y)) = d.q.J (d.F (atLabel s y)) :=
    congrArg (fun v : Q => v.2.1.1) (fields s hs y).eq_of_nhds
  let L := Cartesian.spatial 2
  have sample (s) (hs : s ∈ Ico 0 d.T) (β : Word) (y : Icc a b) :
      spacingJet a b L Cartesian.e none (state q' ∘ d.F) β s y =
      spacingJet a b L Cartesian.e none (state d.q ∘ d.F) β s y :=
    congrArg (fun v : Q => v.2.1.1) (jet_congr (fields s hs y) β).eq_of_nhds
  have mins (s) (hs : s ∈ Ico 0 d.T) :
      packedMin a b L Cartesian.e none (state q' ∘ d.F) s =
      packedMin a b L Cartesian.e none (state d.q ∘ d.F) s := by
    unfold packedMin
    rw [funext (sample s hs [])]
  have slice (s) (hs : s ∈ Ico 0 d.T) :=
    slice_replacement (N := d.N) (ε := ε) (E := w.E) (fields s hs) (positions s hs) (mins s hs)
  refine ⟨{ d with
    q := q'
    initial := ?_
    data := ?_
    low := ?_
    cap := ?_
    rate := ?_
    floor := ?_
    curve := ?_
    balls := ?_
    jets := ?_
    paid := ?_
    restart := ?_ },rfl,rfl,rfl⟩
  · intro y
    have h := (germ 0 zero y).eq_of_nhds
    rw [d.clock,zero_mul,add_zero] at h
    exact h.trans (d.initial y)
  · intro s hs y
    obtain ⟨_,dt,db,smooth,dom,sol⟩ := d.data s hs y
    obtain ⟨graph,_,near⟩ := rep s hs y
    refine ⟨near,dt,db,?_,?_,?_⟩
    · filter_upwards [smooth,(fields s hs y).eventuallyEq_nhds] with z hz he using
        hz.congr_of_eventuallyEq he
    · rw [graph]; exact dom
    · rw [graph]; exact sol
  · exact (mins 0 zero).trans_le d.low
  · intro y
    exact (spacing 0 zero y).trans_le (d.cap y)
  · intro y
    rw [(jet_congr (fields 0 zero y) [none]).eq_of_nhds]
    exact d.rate y
  · intro y
    rw [spacing 0 zero y]; exact d.floor y
  · intro y
    have j : q'.J ∘ d.F =ᶠ[𝓝 (atLabel 0 y)] d.q.J ∘ d.F :=
      (fields 0 zero y).mono fun _ h => congrArg (fun v : Q => v.2.1.1) h
    rw [(jet_congr j [some 0,some 0]).eq_of_nhds]
    exact d.curve y
  · intro y
    rw [(rep 0 zero y).2.1.eq_of_nhds]; exact d.balls y
  · intro y β hβ
    have h : normalUnits ε ∘ (state q' ∘ d.F) =ᶠ[𝓝 (atLabel 0 y)]
        normalUnits ε ∘ (state d.q ∘ d.F) :=
      (fields 0 zero y).mono fun _ eq => congrArg (normalUnits ε) eq
    rw [(jet_congr h β).eq_of_nhds]; exact d.jets y β hβ
  · dsimp only
    intro t ht clock cap rate s hs
    have sub : Icc 0 t ⊆ Ico 0 d.T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
    apply (slice s (sub hs)).mpr
    refine d.paid t ht (clock_replacement clock (fun z hz => (mins z (sub hz)).symm)) ?_ ?_ s hs
    · intro z hz y
      exact (spacing z (sub hz) y).symm.trans_le (cap z hz y)
    · intro z hz y
      have h := rate z hz y
      rw [sample z (sub hz) [none] y,sample 0 zero [none] y] at h
      exact h
  · dsimp only
    intro ht j hj floor paid
    refine d.restart ht j hj ?_ (fun s hs => (slice s hs).mp (paid s hs))
    intro s hs
    exact (floor s hs).trans_eq (mins s hs)

/-- The physical development provides periodicity, the entrance provides
only matching face values, and the end time is unchanged. -/
theorem periodic_trial (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (lapse : FaceValues g) (ht : 0 < t₀) (period : ∀ j : Axis, P.period j = 2*Real.pi)
    (init : FaceValues (fun y : Icc a b => q₀.Φ (atLabel t₀ y))) :
    ∃ e : Trial u q₀ t₀ i ε g w, e.T = d.T ∧
      ∀ j : Axis, Function.Periodic e.q.Φ ((2*Real.pi) • dy j) := by
  obtain ⟨φ,per,germ⟩ := d.periodic_representative lo up lapse ht period init
  obtain ⟨e,hT,_,hq⟩ := d.replace_trial φ germ
  exact ⟨e,hT,by rw [hq]; exact per⟩

end Trial
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

