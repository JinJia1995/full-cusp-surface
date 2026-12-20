import CauchyTheory
import CutoffEnergy
import SliceAddition
import StateBuffer
import EarlyRestart
import PreTube
import CylinderSolve

/-!
# Choice of the two existence times

Before the entrance we may use constants depending on its time.
For the modified data the order of choices matters. First bound the
entire family of modified traces in the fixed spatial norm. Choose the
existence time for this bound and a compact neighborhood of the state
segments. Only then fix the distance to the plane singularity and the
order of the comparison estimates.
-/
namespace Cusp.Reg
open Set Filter Chain Frame Normal FromGraph SimpleWave Strip StripNorm Entry Weights MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {s r h v c ν : ℝ} {U V : D → E} {x : D}

variable [Fintype κ] [DecidableEq κ]
  {Ω : Set E} {m : Measure (ℝ × Icc lo up)}
  {base field : D → E} {T : ℝ}

variable [FiniteDimensional ℝ E] {f : ℝ → E} {w : ℝ → ℝ} {x₀ α d σ : ℝ}
  {K : Set (Q ι E)} {ref : Reference b f w x₀ K} {Z : D → E}
  [IsLocallyFiniteMeasure m]

set_option maxHeartbeats 2400000 in
theorem Geometry.solve_before {P D₀ : ℝ} (geo : Geometry ax aux b A ν)
    (lc : CauchyTheory ax b A Ω m (f ∘ l)) (sub : aux.sys.W ⊆ Ω)
    (wave : Datum b A f w x₀) (ha : 0 < α) (upper : ∀ q, α * deriv w q ≤ 1)
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y)
    (time : h ∈ Ico 0 (Plane.T w x₀)) (last : aux.stop = h)
    (widths : ∀ i, i ≠ ax.k → aux.up i - aux.lo i = up i - lo i)
    (hN : 2*sob (n+1)+1 + sob (n+1) ≤ N)
    (left : aux.lo ax.k < P-(D₀+ν*aux.stop)) (right : P+(D₀+ν*aux.stop) < aux.up ax.k)
    (margin : ∀ q, Metric.closedBall (f q) aux.gap ⊆ aux.sys.W) :
    ∃ η : ℝ, 0 < η ∧ EarlySolve ax aux (f ∘ preLabel w x₀ α h θ l) η P D₀ ν := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨H,compact,inside,near⟩ := plane_buffer wave.smooth.continuous stationary aux.pos margin
  obtain ⟨η,hη,small⟩ := geo.trace_neighborhood widths hN m (half_pos aux.pos)
  obtain ⟨A₀,finite,total⟩ := early_background ax m wave ha upper time stationary
  have range (q) := margin q (Metric.mem_closedBall_self aux.pos.le)
  obtain ⟨_,_,old,_⟩ := geo.pre_tube wave ha upper time range
  have hg : ContDiff ℝ ∞ (f ∘ l) := wave.smooth.comp l.contDiff
  obtain ⟨r,hr,J,_,stay,_,solve⟩ := lc.solve (interior aux.sys.W) H isOpen_interior
    (interior_subset.trans sub) compact inside (2*(1+max A₀ 0)) (by positivity)
  refine ⟨η,hη,r/2,half_pos hr,?_⟩
  intro u hu g sg pg out _ massBound
  let V := f ∘ preLabel w x₀ α h θ l
  have agree (x) (hx : θ x = u) (far : l x ∉ Icc (aux.lo ax.k) (aux.up ax.k)) :
      g x = V x := by
    apply out x hx
    by_contra! too
    obtain ⟨lo',up'⟩ := abs_le.mp too
    have slow := mul_le_mul_of_nonneg_left hu.2 geo.nonneg
    exact far ⟨by linarith only [left,slow,lo'],by linarith only [right,slow,up']⟩
  obtain ⟨close,integral,bound⟩ := small u g V sg old.smooth pg old.per agree massBound
  have here : u ∈ Icc 0 h := last ▸ hu
  have states (z) : g (ax.cylinder u z) ∈ H := by
    apply near (preLabel w x₀ α h θ l (ax.cylinder u z))
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact close _ (ax.cylinder_coord u z).1
  have norm := add_mass ax m sg old.smooth hg integral bound (finite u here) (total u here)
  obtain ⟨U,step⟩ := solve u g sg pg ⟨states,norm⟩
  refine ⟨U,step.tube geo (stay.trans interior_subset) ?_,step.trace⟩
  intro q hq
  constructor <;> linarith only [hq.1,hq.2,hr]

local notation "T₀" => Plane.T w x₀

set_option maxHeartbeats 4000000 in
theorem uniform_restart (ax : Axes e t a y θ l lo up ref.r)
    (lc : CauchyTheory ax b A Ω m (f ∘ l)) (ho : IsOpen Ω)
    (wave : Datum b A f w x₀) (ha : 0 < α) (upper : ∀ q, α * deriv w q ≤ 1)
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y)
    (inside : ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, f x₀ + u • (f q - f x₀) ∈ Ω)
    (hd : 0 < d) (hσ : 0 < σ) (size : σ ≤ ref.r) (sZ : ContDiff ℝ ∞ Z)
    (pZ : ∀ i, Function.Periodic Z (ax.period i))
    (trace : ∀ τ : ℝ, 0 < τ → τ ≤ σ → ∀ x, θ x = T₀-τ →
      modify (restartCut l (ref.track T₀ 0) d) (f x₀)
        (f ∘ preLabel w x₀ α (T₀-τ) θ l) x = Z x) :
    ∃ σ' : ℝ, 0 < σ' ∧ σ' ≤ σ ∧ ∃ outer : Set E, IsCompact outer ∧ outer ⊆ Ω ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ σ' → ∀ {k N : ℕ} {L : ℝ},
      ∀ aux : Region e t (Axes.origin e t) ax.L E k N L,
      aux.start = T₀-τ → aux.stop = T₀+τ →
      (∀ i, i ≠ ax.k → aux.up i - aux.lo i = up i - lo i) →
      2*sob (n+1)+1 + sob (n+1) ≤ N → Geometry ax aux b A ν →
      Ω ⊆ aux.sys.W → NeighborSolve ax aux Z outer m (f ∘ l) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨H,compact,safe,δ,hδ,room⟩ := segment_buffer wave.smooth.continuous stationary ho inside
  obtain ⟨B,_,total⟩ := cutoff_energy (ref := ref) ax m wave ha upper stationary hd hσ size sZ trace
  obtain ⟨r,hr,J,hJ,stay,B₀,solve⟩ :=
    lc.solve Ω H ho Subset.rfl compact safe (2*(1+max B 0)) (by positivity)
  have quarter : 0 < r/4 := by positivity
  refine ⟨min σ (r/4),lt_min hσ quarter,min_le_left _ _,J,hJ,stay,?_⟩
  intro τ hτ tiny k N L aux start finish widths hN geo sub
  obtain ⟨short,small⟩ := le_min_iff.mp tiny
  obtain ⟨η,hη,transfer⟩ := geo.trace_neighborhood widths hN m hδ
  refine ⟨η,B₀,hη,?_⟩
  intro g sg pg out _ massBound
  obtain ⟨close,integral,bound⟩ := transfer aux.start g Z sg sZ pg pZ out massBound
  have states (z) : g (ax.cylinder aux.start z) ∈ H := by
    let x := ax.cylinder aux.start z
    have hx : θ x = aux.start := (ax.cylinder_coord _ _).1
    have mem : g x ∈ Metric.closedBall (Z x) δ := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact close x hx
    rw [← trace τ hτ short x (hx.trans start)] at mem
    exact room (preLabel w x₀ α (T₀-τ) θ l x) _
      (restartCut_range l (ref.track T₀ 0) hd x) mem
  have refBound := total τ hτ short
  rw [← start] at refBound
  have hg : ContDiff ℝ ∞ (f ∘ l) := wave.smooth.comp l.contDiff
  have norm := add_mass ax m sg sZ hg integral bound refBound.1 refBound.2
  obtain ⟨U,step⟩ := solve aux.start g sg pg ⟨states,norm⟩
  have pad : Icc (aux.start-r/4) (aux.stop+r/4) ⊆ Ioo (aux.start-r) (aux.start+r) := by
    intro q hq
    constructor <;> linarith only [hq.1,hq.2,hr,small,start,finish]
  have win : Icc aux.start aux.stop ⊆ Icc (aux.start-r) (aux.start+r) := by
    intro q hq
    exact Ioo_subset_Icc_self (pad ⟨(sub_le_self _ quarter.le).trans hq.1,
      hq.2.trans (le_add_of_nonneg_right quarter.le)⟩)
  exact ⟨r/4,quarter,U,step.tube geo (stay.trans sub) pad,step.trace,
    fun q hq => (step.bounded _ (win hq)).1,fun q hq => (step.bounded _ (win hq)).2.1,
    step.energy.mono win,fun q hq => (step.bounded _ (win hq)).2.2⟩

end
end Cusp.Reg
