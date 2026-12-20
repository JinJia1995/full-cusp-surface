import LocalEvolution

/-!
# Joining the physical solution at the restart

At the restart the two fields agree on a neighborhood of each point.
We can thus keep the initial solution all the way to time zero without
changing any positive-time germ of the evolution. Equality of germs
also preserves the spatial density and hence its integral on a slice.
-/
namespace Cusp.Reg
open Set Filter Chain Entry Normal SimpleWave Strip
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {pre aux : Region e t (Axes.origin e t) ax.L E k N L}
  {s T r : ℝ} {Ω : Set E} {f U V field : D → E}

def full (θ : D →L[ℝ] ℝ) (s : ℝ) (U field : D → E) (x : D) :=
  if θ x ≤ s then U x else field x

theorem Evolution.joined [Fintype ι]
    (ev : Evolution ax aux b A Ω s T r U field) (seg : Segment ax pre f s U)
    (eqns : pre.dir = aux.dir) (eqC : pre.C = aux.C)
    (sub : pre.sys.W ⊆ Ω) (inside : Ω ⊆ aux.sys.W) :
    let W := full θ s U field
    (∀ x, θ x = 0 → W x = f x) ∧
    (∀ i, Function.Periodic W (ax.period i)) ∧
    (∀ x, θ x < T → ContDiffAt ℝ ∞ W x) ∧
    (∀ x, θ x ∈ Ico 0 T → aux.Physical W x) ∧
    (∀ x, θ x ≤ s → W =ᶠ[𝓝 x] U) ∧
    (∀ x, θ x ∈ Ioo 0 T → W =ᶠ[𝓝 x] field) := by
  intro W
  have before (x : D) (hx : θ x ≤ s) : W =ᶠ[𝓝 x] U := by
    rcases hx.eq_or_lt with seam | early
    · filter_upwards [ev.seam x seam] with y hy
      simp only [W,full,hy,ite_self]
    · filter_upwards [(θ.continuous.tendsto x).eventually (gt_mem_nhds early)] with y hy
      exact if_pos (le_of_lt hy)
  have positive (x : D) (hx : θ x ∈ Ioo 0 T) : W =ᶠ[𝓝 x] field := by
    filter_upwards [(θ.continuous.tendsto x).eventually (lt_mem_nhds hx.1)] with y hy
    dsimp only [W,full]
    split
    · next h => exact (ev.early y ⟨hy,h⟩).symm
    · rfl
  refine ⟨?_,?_,?_,?_,before,positive⟩
  · intro x hx
    exact (before x (hx.trans_le ev.start.le)).eq_of_nhds.trans (seg.trace x hx)
  · intro i x
    simp only [W,full,map_add,(ax.common_period i).1,add_zero,seg.tube.per i x,ev.per i x]
  · intro x hx
    rcases le_or_gt (θ x) s with early | late
    · exact seg.tube.smooth.contDiffAt.congr_of_eventuallyEq (before x early)
    · have time : θ x ∈ Ioo 0 T := ⟨ev.start.trans late,hx⟩
      exact (ev.smooth x time).congr_of_eventuallyEq (positive x time)
  · intro x hx
    rcases le_or_gt (θ x) s with early | late
    · obtain ⟨state,law⟩ := seg.tube.phys x ⟨hx.1,early⟩
      rw [eqns,eqC] at law
      have old : aux.Physical U x := ⟨inside (sub state),law⟩
      exact old.congr (before x early)
    · exact (ev.phys x ⟨late.le,hx.2⟩).2.congr (positive x ⟨ev.start.trans late,hx.2⟩)

theorem directional_germ (e : κ → D) (i : κ) {x : D} (h : U =ᶠ[𝓝 x] V) :
    directional e i U x = directional e i V x :=
  (Germ.mixed_eventuallyEq e [i] h).eq_of_nhds

variable [Fintype κ] [DecidableEq κ]

theorem density_germ (e : κ → D) (t : κ) (N : ℕ) (base : D → E)
    {x : D} (h : U =ᶠ[𝓝 x] V) :
    spatialDensity e t N U base x = spatialDensity e t N V base x := by
  refine Finset.sum_congr rfl ?_
  intro α _
  rw [(Germ.mixed_eventuallyEq e α h).eq_of_nhds]

theorem mass_germ (e : κ → D) (t : κ) (N : ℕ) (base : D → E)
    {o : ℝ → D} {L : Point n →L[ℝ] D} {τ : ℝ}
    (h : ∀ z : Icc lo up, U =ᶠ[𝓝 (o τ + L z.val)] V) :
    mass e t N lo up o L U base τ = mass e t N lo up o L V base τ := by
  have eq (z : Icc lo up) := density_germ e t N base (h z)
  unfold mass
  simp only [eq]

end
end Cusp.Reg
