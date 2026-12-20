import SliceData
import SlicePath
import Envelope
import ValuePair

/-!
# Pointwise bounds for the six graph differences

Pair the five components of q with the position difference. The L²
estimate with density J is sufficient for every component, because
the time integral of the resulting square root loss stays bounded.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {κ D Ω T : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {u q r : T → D → Q ι E} {f φ ψ : T → D → ℝ}
  {α : List κ}
  [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

def join (u : D → Q ι E) (f : D → ℝ) (x : D) := (u x, f x)

theorem join_smooth {v : D → Q ι E} {g : D → ℝ} (hu : ContDiff ℝ ∞ v)
    (hf : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (join v g) := hu.prodMk hf

omit [Fintype κ] [DecidableEq κ] in
theorem join_mixed (e : κ → D) (β : List κ) {v : D → Q ι E} {g : D → ℝ}
    (hu : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ g) (x : D) :
    mixed e β (join v g) x = (mixed e β v x,mixed e β g x) :=
  Prod.ext (ValuePair.project e β (join_smooth hu hf)
    (ContinuousLinearMap.fst ℝ (Q ι E) ℝ) x).symm
    (ValuePair.project e β (join_smooth hu hf) (ContinuousLinearMap.snd ℝ (Q ι E) ℝ) x).symm

omit [NormedSpace ℝ E] in
theorem joint_sq (w : Q ι E) (p : ℝ) {n : ℕ} {J : ℝ} (hj : 0 ≤ J) (hi : J ≤ 1) :
    J * ‖(w,p)‖^2 ≤ density N n J w p := by
  rw [Prod.norm_def]
  rcases max_choice ‖w‖ ‖p‖ with he | he
  · rw [he]
    exact full_sq w p hj hi
  rw [he, Real.norm_eq_abs, sq_abs]
  refine (mul_le_of_le_one_left (sq_nonneg _) hi).trans (le_trans ?_ (base_le w p hj))
  exact ((le_add_of_nonneg_left (sq_nonneg ‖w.1‖)).trans
    (le_add_of_nonneg_right (sq_nonneg w.2.1.1))).trans
      (le_add_of_nonneg_right (sq_nonnegative w.2.1.2))

theorem Energy.joint (h : Energy m P d N e t X u f) (β : List κ) (hn : β.length ≤ N)
    (s : T) :
    Slice.weight P d β.length (β.count t) s *
      Exchange.size m (P.J s) (fun z => mixed e β (join (u s) (f s)) (X s z)) ≤ P.F s := by
  have hc := join_smooth (h.field s) (h.position s)
  refine h.dominate hn s (P.cont s) (fun z => (P.pos s).le.trans (P.lo s z))
    ((Composition.smooth e β hc).continuous.comp (h.chart s)) ?_
  intro z
  rw [join_mixed e β (h.field s) (h.position s)]
  exact joint_sq _ _ ((P.pos s).le.trans (P.lo s z)) (P.hi s z)

theorem Energy.low_time (h : Energy m P d N e t X u f) {B : Finset (List κ)} {C : ℝ}
    (hb : Embedding.Spatial m d N t e X (fun s => join (u s) (f s)) B C)
    (hn : 8 * sob d ≤ N) (γ : List κ) (hγ : γ.length < 7 * sob d) (s : T) (z : Ω) :
    ‖mixed e (γ ++ [t]) (join (u s) (f s)) (X s z)‖ ≤
      C * B.card * P.μ s ^ (-1/2 : ℝ) * P.F s :=
  hb.time_weighted hn h.chart (fun s => join_smooth (h.field s) (h.position s)) h.joint γ hγ s z

end
end Cusp.StripNorm
