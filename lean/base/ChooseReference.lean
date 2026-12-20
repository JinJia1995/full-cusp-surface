import ReferenceMargin
import GlobalData
import Cylinder

/-!
# Choosing the two reference bounds after the restart

The unperturbed restart datum has zero mass relative to itself, so the
same local existence theorem used for the perturbations supplies its
solution. Periodicity carries the state margin on the cylinder to the
whole comparison cell. We can now bound the finitely many spatial
derivatives of the two references on their respective compact cells
and take one common comparison constant.
-/
namespace Cusp.Reg
open Set SimpleWave Strip Entry MeasureTheory
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}

def ReferenceTube (ax : Axes e t a y θ l lo up R)
    (aux : Region e t (Axes.origin e t) ax.L E k N L) (g : D → E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ V : D → E, Tube ax aux (aux.start-ε) (aux.stop+ε) V ∧
    (∀ x, θ x = aux.start → V x = g x) ∧ aux.Cauchy g V ∧ aux.Reference V

theorem choose_reference [Fintype κ] [DecidableEq κ] (ax : Axes e t a y θ l lo up R)
    (pre aux : Region e t (Axes.origin e t) ax.L E k N L)
    {V g : D → E} {outer : Set E} {m : Measure (ℝ × Icc lo up)} {base : D → E}
    (smooth : ContDiff ℝ ∞ V)
    (room : ∀ s ∈ Icc pre.start pre.stop, ∀ z,
      Metric.closedBall (V (liftCell pre.lo pre.up (Axes.origin e t) ax.L s z))
        pre.gap ⊆ pre.sys.W)
    (hg : ContDiff ℝ ∞ g) (periodic : ∀ i, Function.Periodic g (ax.period i))
    (solve : NeighborSolve ax aux g outer m base)
    (margin : ∀ u ∈ outer, Metric.closedBall u aux.gap ⊆ aux.sys.W)
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w) :
    ∃ M : ℝ, L ≤ M ∧ ∃ hM : 0 ≤ M, (pre.withLevel M hM).Reference V ∧
      ReferenceTube ax (aux.withLevel M hM) g := by
  obtain ⟨η,_,_,localSolve⟩ := solve
  have same : mass e t N aux.lo aux.up (Axes.origin e t) ax.L g g aux.start ≤ η^2 := by
    simp [mass,spatialDensity,sq_nonneg]
  obtain ⟨ε,hε,Y,tube,trace,range,_⟩ := localSolve g hg periodic (fun _ _ _ => rfl)
    (fun _ _ => Metric.mem_closedBall_self (half_pos aux.pos).le) same
  have full (x : D) (hx : θ x ∈ Icc aux.start aux.stop) : Y x ∈ outer := by
    obtain ⟨z,Δ,loc,per,_⟩ := ax.cylinder_pair span tube.per tube.per x
    rw [loc,per _]
    exact range _ hx z
  have clock (s : ℝ) (z : Point n) : θ (Axes.origin e t s + ax.L z) = s := by
    simp [Axes.origin,map_smul,ax.time,ax.horizontal]
  have sub : Icc aux.start aux.stop ⊆ Icc (aux.start-ε) (aux.stop+ε) :=
    Icc_subset_Icc (sub_le_self _ hε.le) (le_add_of_nonneg_right hε.le)
  obtain ⟨B,hB,bound⟩ := reference_level ax pre smooth
  obtain ⟨C,_,bound₂⟩ := reference_level ax aux tube.smooth
  let M := max L (max B C)
  have h₁ : B ≤ M := (le_max_left B C).trans (le_max_right _ _)
  have h₂ : C ≤ M := (le_max_right B C).trans (le_max_right _ _)
  have hM : 0 ≤ M := hB.le.trans h₁
  refine ⟨M,le_max_left _ _,hM,⟨room,?_⟩,ε,hε,Y,⟨tube.smooth,tube.per,tube.phys⟩,
    trace,⟨tube.smooth,?_,fun z _ => trace _ (clock _ z)⟩,?_,?_⟩
  · intro s hs z α ha ht
    exact (bound s hs z α ha ht).trans h₁
  · intro s hs z
    exact (tube.phys _ ((clock s z.val).symm ▸ sub hs)).2
  · intro s hs z
    exact margin _ (full _ ((clock s z.val).symm ▸ hs))
  · intro s hs z α ha ht
    exact (bound₂ s hs z α ha ht).trans h₂

end Cusp.Reg
