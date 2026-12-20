import JointEnergy

/-!
# First derivatives on a temporary time interval

The closeness hypothesis includes every word of length one. Hence
the constant needed on the compact set is the sum of the radius and
a bound on first derivatives of the reference graph.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [Nonempty Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {B : Finset (List κ)} {C radius v ε j c R : ℝ} {left right center : Set Ω}
variable {Jt : ℝ → Ω → ℝ} {ε₀ j₀ : ℝ}

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

omit [BorelSpace Ω] [IsFiniteMeasure m] in
theorem first_size {B₀ : ℝ} (hz : envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius)
    (hr : ∀ z i, ‖directional e i r (X τ z)‖ ≤ B₀) (z : Ω) (i : κ) :
    ‖directional e i q (X τ z)‖ ≤ radius + B₀ := by
  have hn : [i].length < 7 * sob d := by simp only [List.length_cons,List.length_nil,sob]; omega
  have hu := w.slab.low_iff.mp hz [i] hn z
  rw [join_mixed e [i] w.slab.field w.slab.position, Chain.mixed_sub e [i] w.graph w.ref] at hu
  have hd : ‖directional e i q (X τ z) - directional e i r (X τ z)‖ ≤ radius :=
    (norm_fst_le _).trans hu
  calc
    _ = ‖(directional e i q (X τ z) - directional e i r (X τ z)) +
        directional e i r (X τ z)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hd (hr z i))

end Window
end
end Cusp.StripNorm
