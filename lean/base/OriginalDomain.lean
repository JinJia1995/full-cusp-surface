import CauchyTheory
import PathLimit

/-!
# Maximality in the original physical state domain

The construction takes place in a smaller state domain. Uniqueness
for the original Cauchy problem identifies any competing smooth
solution on every shorter closed interval. A solution reaching even
the terminal slice would give a local extension at the singular point.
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


def SmoothLifespan (ax : Axes e t a y θ l lo up R) (b : Symbols ι E)
    (A : E → E →L[ℝ] E) (Ω : Set E) (g : D → E) (T : ℝ) (U : D → E) : Prop :=
  (∀ q ∈ Ico 0 T,
    CauchyStep e t a y b A ax.period Ω ax.cylinder 0 q (fun z => g (ax.cylinder 0 z)) U) ∧
  ∀ q : ℝ, 0 ≤ q → ∀ V : D → E,
    CauchyStep e t a y b A ax.period Ω ax.cylinder 0 q (fun z => g (ax.cylinder 0 z)) V →
    q < T ∧ ∀ x, θ x ∈ Icc 0 q → U x = V x

theorem CauchyTheory.first_singularity {g : D → E} {ε m₀ M₀ B Lp : ℝ}
    (lc : CauchyTheory ax b A Ω m base)
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (trace : ∀ x, θ x = 0 → U x = g x) (per : ∀ i, Function.Periodic U (ax.period i))
    (phys : ∀ x, θ x ∈ Ico 0 T → U x ∈ Ω ∧ ContDiffAt ℝ ∞ U x ∧
      PhysicalEquation e t a y b A U x)
    (hs : 0 < s) (ht : s < T) (path : SingularPath ax U s T ε m₀ M₀ B Lp) :
    SmoothLifespan ax b A Ω g T U := by
  have run (q : ℝ) (hq : q ∈ Ico 0 T) :
      CauchyStep e t a y b A ax.period Ω ax.cylinder 0 q (fun z => g (ax.cylinder 0 z)) U := by
    refine ⟨fun z => trace _ (ax.cylinder_coord 0 z).1,per,?_⟩
    intro v hv z
    have here : θ (ax.cylinder v z) ∈ Ico 0 T := by
      rw [(ax.cylinder_coord v z).1]
      exact ⟨hv.1,hv.2.trans_lt hq.2⟩
    exact phys _ here
  refine ⟨run,?_⟩
  intro q hq V competing
  have same (u : ℝ) (hu : u ∈ Ico 0 T) (le : u ≤ q) :
      ∀ x, θ x ∈ Icc 0 u → U x = V x := by
    have yes := lc.unique 0 u q hu.1 hq g U V (run u hu) competing
    rwa [min_eq_left le] at yes
  by_cases early : q < T
  · exact ⟨early,same q ⟨hq,early⟩ le_rfl⟩
  have late := le_of_not_gt early
  obtain ⟨z,p,_,no⟩ := path.no_extension ht
  have here : θ (ax.labelLine T z p) ∈ Icc 0 q := by
    rw [(ax.labelLine_coord T z p).1]
    exact ⟨(hs.trans ht).le,late⟩
  have smooth := (competing.full span _ here).2.1
  exfalso
  refine no V (smooth.of_le (by simp)) (Eventually.of_forall ?_)
  intro x hx
  have hx₀ := (hs.trans hx.1).le
  exact (same _ ⟨hx₀,hx.2⟩ (hx.2.le.trans late) x ⟨hx₀,le_rfl⟩).symm

end
end Cusp.Reg
