import TestedChart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regularity of the tested density in spacetime

We form every column on the full chart before restricting to a time
slice. Only the top order transverse columns divide by the spacing.
For the state value we differentiate the squared norm directly, which
also covers points where the state difference is zero.
-/
namespace Cusp.StripNorm
open Chain Frame LocalEnergy Column Geometric
open scoped ContDiff
noncomputable section

theorem norm_sq_smooth (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2) :=
  contDiff_norm_sq ℝ

variable {ι κ E D : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D}

theorem testedPair_smooth {A : D → Form E} {v u : D → E} {y : D → ι → E}
    (hA : ContDiffAt ℝ 1 A x) (hv : ContDiffAt ℝ 1 v x) (hu : ContDiffAt ℝ 1 u x)
    (hy : ∀ i, ContDiffAt ℝ 1 (fun z => y z i) x) :
    ContDiffAt ℝ 1 (fun z => testedPair (A z) (v z) (u z) (y z)) x :=
  ((hA.clm_apply hv).clm_apply hu).add
    (ContDiffAt.sum fun i _ => (hA.clm_apply (hy i)).clm_apply (hy i))

theorem testedPair_nonneg {A : Form E} {v u : E} (y : ι → E)
    (hA : ∀ w, 0 ≤ A w w) (h : 0 ≤ A v u) : 0 ≤ testedPair A v u y :=
  add_nonneg h (Finset.sum_nonneg fun _ _ => hA _)

variable [DecidableEq ι] {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → Form E}

def chartSquare (N : ℕ) (e : κ → D) (q r : D → Q ι E) (φ ψ : D → ℝ)
    (b : Normal.Symbols ι E) (S : Q ι E → Form E) (η : D → ℝ) (α : List κ) (x : D) : ℝ :=
  testedDensity N α.length (b.coeff (q x)) (S (q x)) (η x)
    (mixed e α (q-r) x) (mixed e α (φ-ψ) x)

theorem chart_on_slice {Ω T : Type*} (N : ℕ) (e : κ → D) (X : T → Ω → D)
    (q r : T → D → Q ι E) (φ ψ : T → D → ℝ) (b : Normal.Symbols ι E)
    (S : Q ι E → Form E) (η : T → D → ℝ) (s : T) (α : List κ) (z : Ω) :
    chartTerm N e X q r φ ψ b S (fun i u => η i (X i u)) s α z =
      chartSquare N e (q s) (r s) (φ s) (ψ s) b S (η s) α (X s z) := rfl

/-- At the last order the test is the original positive form. At lower
orders only the longitudinal term requires a multiplier inequality. -/
theorem chart_nonneg (N : ℕ) (e : κ → D) (α : List κ)
    (hJ : 0 ≤ (q x).2.1.1) (hS : ∀ v, 0 ≤ S (q x) v v)
    (ht : α.length ≠ N → ∀ v, 0 ≤ S (q x) v (v - η x • (b.coeff (q x)).M v)) :
    0 ≤ chartSquare N e q r φ ψ b S η α x := by
  have hv (v : E) : 0 ≤ S (q x) v (testVector N α.length (b.coeff (q x)) (η x) v) := by
    unfold testVector
    split
    · exact hS v
    · exact ht ‹_› v
  unfold chartSquare testedDensity
  exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (testedPair_nonneg _ hS (hS _))) (mul_nonneg hJ (testedPair_nonneg _ hS (hv _)))

set_option maxHeartbeats 700000 in
/-- The matrix fields are differentiable on the state chart. Here all
their arguments, the differentiated columns, and the test coefficient
are functions on the same spacetime domain. -/
theorem chart_smooth (N : ℕ) (e : κ → D) (α : List κ)
    (hq : ContDiff ℝ ∞ q) (hu : ContDiff ℝ ∞ (q-r)) (hf : ContDiff ℝ ∞ (φ-ψ))
    (hb : b.RegularAt (q x)) (hS : ContDiffAt ℝ 1 S (q x))
    (hη : ContDiffAt ℝ 1 η x) (hJ : (q x).2.1.1 ≠ 0)
    (hNorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2)) :
    ContDiffAt ℝ 1 (chartSquare N e q r φ ψ b S η α) x := by
  let c := fun z => b.coeff (q z)
  let w := mixed e α (q-r)
  have hw : ContDiffAt ℝ 1 w x := (Composition.smooth e α hu).contDiffAt.of_le (by simp)
  have hp : ContDiffAt ℝ 1 (mixed e α (φ-ψ)) x :=
    (Composition.smooth e α hf).contDiffAt.of_le (by simp)
  have hA : ContDiffAt ℝ 1 (fun z => S (q z)) x :=
    hS.comp x (hq.contDiffAt.of_le (by simp))
  have hc := hb.smooth
  have hj : ContDiffAt ℝ 1 (fun z => (c z).J) x :=
    (hc.J.comp x hq.contDiffAt).of_le (by simp)
  have hM : ContDiffAt ℝ 1 (fun z => (c z).M) x :=
    (hc.M.comp x hq.contDiffAt).of_le (by simp)
  have hR : ContDiffAt ℝ 1 (fun z => (c z).R) x :=
    (hc.R.comp x hq.contDiffAt).of_le (by simp)
  have hV : ContDiffAt ℝ 1 (fun z => (c z).V) x :=
    (hc.V.comp x hq.contDiffAt).of_le (by simp)
  have hC (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).C i) x :=
    ((hc.transverse i).comp x hq.contDiffAt).of_le (by simp)
  have hRi (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).Ri i) x :=
    ((hc.Ri i).comp x hq.contDiffAt).of_le (by simp)
  have hk (i : ι) : ContDiffAt ℝ 1 (fun z => (column (w z)).k i) x :=
    contDiffAt_pi.mp hw.snd.fst.snd i
  have hy (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).Y (column (w z)) i) x :=
    (contDiffAt_pi.mp hw.snd.snd.snd i).sub ((hk i).smul hV)
  have hz : ContDiffAt ℝ 1 (fun z => (c z).Z (column (w z))) x :=
    (hM.clm_apply hw.snd.snd.fst).add
      (ContDiffAt.sum fun i _ => (hC i).clm_apply (hy i))
  have ht : ContDiffAt ℝ 1 (fun z =>
      testVector N α.length (c z) (η z) ((c z).Z (column (w z)))) x := by
    unfold testVector
    by_cases he : α.length = N
    · simp only [if_pos he]
      exact hz
    · simp only [if_neg he]
      exact hz.sub (hη.smul (hM.clm_apply hz))
  have hB (i : ι) : ContDiffAt ℝ 1
      (fun z => transverseColumns N α.length (c z) (column (w z)) i) x := by
    unfold transverseColumns
    by_cases he : α.length = N
    · simp only [if_pos he]
      exact (hy i).sub (((hk i).div hj hJ).smul hR)
    · simp only [if_neg he]
      exact hy i
  have hx : ContDiffAt ℝ 1 (fun z => Xa (c z) (column (w z))) x :=
    (hj.smul hw.snd.snd.fst).add (ContDiffAt.sum fun i _ => (hk i).smul (hRi i))
  have ha : ContDiffAt ℝ 1 (fun z => Gₐ (c z) (column (w z))) x :=
    (hj.smul hx).sub (hw.snd.fst.fst.smul hR)
  have hi (i : ι) : ContDiffAt ℝ 1 (fun z => Gᵢ (c z) (column (w z)) i) x :=
    (hj.smul (hy i)).sub ((hk i).smul hR)
  unfold chartSquare testedDensity
  refine (((hNorm.contDiffAt.comp x hw.fst).add (hp.pow 2)).add ?_).add (hj.mul ?_)
  · exact testedPair_smooth hA ha ha hi
  · exact testedPair_smooth hA hz ht hB

end
end Cusp.StripNorm
