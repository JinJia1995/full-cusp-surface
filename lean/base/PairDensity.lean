import RowSquares
import TimePair

/-!
# Estimating all the state pairings at one top order word

The last two terms come from moving a single time derivative.
No multiple of the number of time derivatives occurs in the
fine and rough pairings. The spatial divergence keeps its sign.
-/
namespace Cusp.TopTest
open MeasureTheory
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a μ D H M : ℝ} {p : ℕ}

def major (ι : Type*) (μ D M H : ℝ) (p : ℕ) (s f g y : ℝ) :=
  2 * μ ^ (-(4:ℝ)/5) * s +
    μ ^ (-(1:ℝ)/5) * (Jet.fineCost ι M H * f) +
    μ ^ ((4:ℝ)/5) * (Jet.roughCost ι M H * g) +
    (p:ℝ) * D * (μ ^ (-(7:ℝ)/10) * s + H * M * μ ^ (-(13:ℝ)/10) * y)

namespace Jet
variable (j : Jet ι E)

def transverseSquare := j.c.J * Equivalence.sq (j.c.Y j.u)
def stateSquare := j.c.J * j.columnSquare
def fluxRest := j.geoRate - j.χ^2 *
    (deriv (j.flux .a) 0 + ∑ i, deriv (j.flux (.y i)) 0)

theorem split_rest : j.rest = j.χ^2 * j.remaining + j.fluxRest := by
  unfold rest fluxRest
  ring

theorem remaining_upper (hg : Equivalence.Bounds j.c a M)
    (hs : ∀ v, Equivalence.Compare H (j.A v v) (‖v‖^2))
    (hm : 0 < μ) (hl : μ ≤ j.c.J) (hi : j.c.J ≤ 1) (hd : |j.dJ .t| ≤ D) :
    j.remaining ≤ major ι μ D M H j.p j.stateSquare j.fineRows j.roughRows j.transverseSquare := by
  have huv := (sub_le_iff_le_add.mp (j.pair_bound hm hl hi)).trans
    (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (j.fine_square hg hs) (Real.rpow_pos_of_pos hm _).le))
      (mul_le_mul_of_nonneg_left (j.rough_square hg hs) (Real.rpow_pos_of_pos hm _).le))
      (j.time_pair hg hs hm hl hd))
  exact huv

theorem rest_upper (hg : Equivalence.Bounds j.c a M)
    (hs : ∀ v, Equivalence.Compare H (j.A v v) (‖v‖^2))
    (hm : 0 < μ) (hl : μ ≤ j.c.J) (hi : j.c.J ≤ 1)
    (hd : |j.dJ .t| ≤ D) (hχ : j.χ ^ 2 ≤ 1) :
    j.rest ≤ major ι μ D M H j.p j.stateSquare j.fineRows j.roughRows j.transverseSquare +
      j.fluxRest := by
  have hM := zero_le_one.trans hg.one
  have hH := zero_le_one.trans (hs 0).one
  have hD := (abs_nonneg _).trans hd
  have hs' : 0 ≤ j.stateSquare := mul_nonneg j.positive.le j.column_nonneg
  have hy : 0 ≤ j.transverseSquare := mul_nonneg j.positive.le (Equivalence.sq_nonnegative _)
  have hf := mul_nonneg (fineCost_nonneg ι M H) j.fineRows_nonneg
  have hr := mul_nonneg (roughCost_nonneg ι M H) j.roughRows_nonneg
  rw [j.split_rest]
  refine add_le_add ((mul_le_mul_of_nonneg_left (j.remaining_upper hg hs hm hl hi hd)
    (sq_nonneg _)).trans (mul_le_of_le_one_left ?_ hχ)) le_rfl
  unfold major
  positivity

end Jet
end
end Cusp.TopTest
