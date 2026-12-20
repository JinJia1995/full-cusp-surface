import StripNorm

/-!
# Reading the integral estimates from the full strip norm

The inequality for a single word follows from nonnegativity of every
other term. The estimates below have constant one even when some of
the arrays are empty.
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

theorem array_cont {B : Type*} [NormedAddCommGroup B] {Z : Type*} [TopologicalSpace Z]
    {v : Z → ι → B} (hv : Continuous v) :
    Continuous (fun z => Equivalence.sq (v z)) :=
  continuous_finset_sum _ fun i _ => ((continuous_apply i).comp hv).norm.pow 2

omit [DecidableEq κ] [Fintype κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [IsFiniteMeasure m] [NormedSpace ℝ E] in
theorem density_cont {w : Ω → Q ι E} {p J : Ω → ℝ}
    (hw : Continuous w) (hp : Continuous p) (hj : Continuous J) (hne : ∀ z, J z ≠ 0)
    (n N : ℕ) : Continuous (fun z => density N n (J z) (w z) (p z)) := by
  have hb : Continuous (fun z => base (w z) (p z)) :=
    (((hw.fst.norm.pow 2).add (hp.pow 2)).add (hw.snd.fst.fst.pow 2)).add
      (array_cont hw.snd.fst.snd)
  have hs : Continuous (fun z => state (w z)) :=
    (hw.snd.snd.fst.norm.pow 2).add (array_cont hw.snd.snd.snd)
  unfold density
  refine (hb.add (hj.mul hs)).add ?_
  by_cases hh : n = N
  · simp only [if_pos hh]
    exact (array_cont hw.snd.fst.snd).div hj hne
  · simp only [if_neg hh]
    exact continuous_const

namespace Energy
variable (h : Energy m P d N e t X u f)
include h

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem continuous (α : List κ) (s : T) :
    Continuous (fun z => mixed e α (u s) (X s z)) :=
  (Composition.smooth e α (h.field s)).continuous.comp (h.chart s)

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem term_cont (α : List κ) (s : T) : Continuous (term P N e X u f α s) :=
  density_cont (h.continuous α s)
    ((Composition.smooth e α (h.position s)).continuous.comp (h.chart s)) (P.cont s)
    (fun z => ((P.pos s).trans_le (P.lo s z)).ne') _ _

omit h [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] in
theorem term_pos (s : T) (z : Ω) : 0 ≤ term P N e X u f α s z :=
  (base_nonneg _ _).trans (base_le _ _ ((P.pos s).le.trans (P.lo s z)))

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem budget (hn : α.length ≤ N) (s : T) :
    Slice.weight P d α.length (α.count t) s ^ 2 *
      (∫ z, term P N e X u f α s z ∂m) ≤ P.F s ^ 2 := by
  rw [← h.identity s, total]
  exact Finset.single_le_sum (f := fun β => Slice.weight P d β.length (β.count t) s ^ 2 *
    (∫ z, term P N e X u f β s z ∂m))
    (fun _ _ => mul_nonneg (sq_nonneg _) (integral_nonneg (term_pos s))) (mem_words.mpr hn)

theorem dominate {B : Type*} [NormedAddCommGroup B] {g : Ω → B} {J : Ω → ℝ}
    (hn : α.length ≤ N) (s : T) (hj : Continuous J) (hp : ∀ z, 0 ≤ J z)
    (hc : Continuous g) (he : ∀ z, J z * ‖g z‖^2 ≤ term P N e X u f α s z) :
    Slice.weight P d α.length (α.count t) s * Exchange.size m J g ≤ P.F s := by
  refine le_of_sq_le_sq ?_ (P.nonneg s)
  rw [mul_pow, Exchange.size_sq (Filter.Eventually.of_forall hp)]
  exact (mul_le_mul_of_nonneg_left (integral_mono (int_sq m hj hc)
    (Cusp.Spatial.integrable_slice m (h.term_cont α s)) he) (sq_nonneg _)).trans (h.budget hn s)

theorem weighted (α : List κ) (hn : α.length ≤ N) (s : T) :
    Slice.weight P d α.length (α.count t) s *
      Exchange.size m (P.J s) (fun z => mixed e α (u s) (X s z)) ≤ P.F s :=
  h.dominate hn s (P.cont s) (fun z => (P.pos s).le.trans (P.lo s z)) (h.continuous α s)
    (fun z => full_sq _ _ ((P.pos s).le.trans (P.lo s z)) (P.hi s z))

theorem geometry (α : List κ) (hn : α.length ≤ N) (s : T) :
    Slice.weight P d α.length (α.count t) s * Exchange.size m 1
      (fun z => mixed e α (u s) (X s z) - πH ι E (mixed e α (u s) (X s z))) ≤ P.F s := by
  refine h.dominate hn s continuous_const (fun _ => zero_le_one)
    ((h.continuous α s).sub ((πH ι E).continuous.comp (h.continuous α s))) ?_
  intro z
  rw [Pi.one_apply, one_mul]
  exact (geometry_sq _ _).trans (base_le _ _ ((P.pos s).le.trans (P.lo s z)))

theorem fields (α : List κ) (hn : α.length ≤ N) (s : T) :
    Slice.weight P d α.length (α.count t) s * Exchange.size m (P.J s)
      (fun z => H ι E (mixed e α (u s) (X s z))) ≤ P.F s := by
  have hp (z : Ω) := (P.pos s).le.trans (P.lo s z)
  refine h.dominate hn s (P.cont s) hp ((H ι E).continuous.comp (h.continuous α s)) ?_
  exact fun z => (mul_le_mul_of_nonneg_left (state_sq _) (hp z)).trans (state_le _ _ (hp z))

theorem slopes (α : List κ) (hn : α.length ≤ N) (s : T) :
    Slice.weight P d α.length (α.count t) s * Exchange.size m (P.J s)
      (fun z => (mixed e α (u s) (X s z)).2.1.2) ≤ P.F s := by
  have hp (z : Ω) := (P.pos s).le.trans (P.lo s z)
  refine h.dominate hn s (P.cont s) hp (h.continuous α s).snd.fst.snd ?_
  intro z
  refine (mul_le_of_le_one_left (sq_nonneg _) (P.hi s z)).trans ?_
  refine (array_sq _).trans (le_trans ?_ (base_le _ _ (hp z)))
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

theorem top_slope (hn : α.length = N) (s : T) :
    Slice.weight P d α.length (α.count t) s * Exchange.size m (fun z => (P.J s z)⁻¹)
      (fun z => (mixed e α (u s) (X s z)).2.1.2) ≤ P.F s := by
  have hp (z : Ω) := (P.pos s).trans_le (P.lo s z)
  refine h.dominate hn.le s ((P.cont s).inv₀ fun z => (hp z).ne')
    (fun z => (inv_pos.mpr (hp z)).le) (h.continuous α s).snd.fst.snd ?_
  intro z
  rw [inv_mul_eq_div]
  unfold term
  rw [hn]
  exact (div_le_div_of_nonneg_right (array_sq _) (hp z).le).trans (inverse_le _ _ (hp z).le)

theorem geom_control (hn : α.length ≤ N) :
    Control m (Selection.flat P) (Slice.weight P d α.length (α.count t))
      (fun s z => mixed e α (u s) (X s z) - πH ι E (mixed e α (u s) (X s z))) :=
  of_size (fun s => (h.continuous α s).sub ((πH ι E).continuous.comp (h.continuous α s)))
    zero_le_one (fun s => by rw [one_mul]; exact h.geometry α hn s)

theorem state_control (hn : α.length ≤ N) :
    Control m P (Slice.weight P d α.length (α.count t))
      (fun s z => H ι E (mixed e α (u s) (X s z))) :=
  of_size (fun s => (H ι E).continuous.comp (h.continuous α s))
    zero_le_one (fun s => by rw [one_mul]; exact h.fields α hn s)

end Energy
end
end Cusp.StripNorm
