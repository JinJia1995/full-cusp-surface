import ConeBase
import PlaneCell
import CompactMetric

/-!
# From the physical coefficients to a symmetric system on the cell

The distinguished coordinate and the transverse coordinates form a
permutation of the coordinate axes. Use the same permutation for the
directions and the coefficient matrices. The flux in a coordinate
direction is the symmetrizer applied to its coefficient matrix.
-/
namespace Cusp.Reg
open Set LocalEnergy Normal SimpleWave Strip
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}

theorem physical_ordering (ax : Axes e t a y θ l lo up R) (inj : Function.Injective ax.j) :
    ∃ p : Option ι ≃ Fin (n+1), p none = ax.k ∧ ∀ i, p (some i) = ax.j i := by
  let index : Option ι → Fin (n+1) := fun
    | none => ax.k
    | some i => ax.j i
  have bij : Function.Bijective index := by
    constructor
    · intro i j h
      cases i <;> cases j
      · rfl
      · exact (ax.distinct _ h.symm).elim
      · exact (ax.distinct _ h).elim
      · exact congrArg some (inj h)
    · intro j
      rcases ax.full j with eq | ⟨i,eq⟩
      · exact ⟨none,eq.symm⟩
      · exact ⟨some i,eq.symm⟩
  exact ⟨Equiv.ofBijective index bij,rfl,fun _ => rfl⟩

variable [Fintype ι] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1600000 in
theorem physical_system (ax : Axes e t a y θ l lo up R) (inj : Function.Injective ax.j)
    (b : Symbols ι E) (A : E → E →L[ℝ] E) (W : Set E) (B : E → Form E)
    (hW : IsCompact W) (hB : ∀ w ∈ W, ContDiffAt ℝ 1 B w)
    (pos : ∀ w ∈ W, ∀ z, z ≠ 0 → 0 < B w z z)
    (symm : ∀ w ∈ W, ∀ p q, B w p q = B w q p)
    (hA : ∀ w ∈ W, ContDiffAt ℝ ∞ A w)
    (hD : ∀ i, ∀ w ∈ W, ContDiffAt ℝ ∞ (b.D i) w)
    (adjA : ∀ w ∈ W, ∀ p q, B w (A w p) q = B w p (A w q))
    (adjD : ∀ i, ∀ w ∈ W, ∀ p q, B w (b.D i w p) q = B w p (b.D i w q)) :
    ∃ (dir : Fin (n+1) → κ) (C : Fin (n+1) → E → E →L[ℝ] E) (F : Fin (n+1) → E → Form E),
      (∀ j, ax.L (Pi.single j 1) = e (dir j)) ∧
      (∀ z : E, ∀ d : κ → E, (∑ j, C j z (d (dir j))) =
        A z (d a) + ∑ i, b.D i z (d (y i))) ∧
      ∃ sys : System e t dir C B F 0 0, sys.W = W := by
  classical
  obtain ⟨p,main,cross⟩ := physical_ordering ax inj
  let axis : Option ι → κ := fun
    | none => a
    | some i => y i
  let coeff : Option ι → E → E →L[ℝ] E := fun
    | none => A
    | some i => b.D i
  let dir := fun j => axis (p.symm j)
  let C := fun j => coeff (p.symm j)
  let F := fun j w => (B w).comp (C j w)
  have normal (j) : ax.L (Pi.single j 1) = e (dir j) := by
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [show dir (p i) = axis i by simp only [dir,p.symm_apply_apply]]
    cases i with
    | none => rw [main]; exact ax.normal
    | some i => rw [cross]; exact ax.transverse i
  have spatial (j) : dir j ≠ t := by
    intro h
    have hor := ax.horizontal (Pi.single j 1)
    rw [normal j,h,ax.time] at hor
    exact one_ne_zero hor
  have hC (j) : ∀ w ∈ W, ContDiffAt ℝ ∞ (C j) w := by
    unfold C
    cases p.symm j with
    | none => exact hA
    | some i => exact hD i
  have hF (j) (w) (hw : w ∈ W) : ContDiffAt ℝ 1 (F j) w :=
    (hB w hw).clm_comp ((hC j w hw).of_le (by simp))
  have fact (j) : ∀ w ∈ W, ∀ x z, F j w x z = B w x (C j w z) := by
    unfold F C
    cases p.symm j with
    | none => exact adjA
    | some i => exact adjD i
  have symF (j) (w) (hw : w ∈ W) (x z) : F j w x z = F j w z x :=
    (fact j w hw x z).trans (symm w hw x (C j w z))
  obtain ⟨lower,upper,hl,hu,metric⟩ := compact_metric hW hB pos
  let sys : System e t dir C B F 0 0 :=
    ⟨W,hW,by decide,spatial,0,le_rfl,lower,upper,hl,hu,hC,hB,hF,symm,symF,fact,metric⟩
  refine ⟨dir,C,F,normal,?_,sys,rfl⟩
  intro z d
  rw [← p.sum_comp (fun j => C j z (d (dir j)))]
  simp only [C,dir,p.symm_apply_apply,Fintype.sum_option]
  rfl

end Cusp.Reg
