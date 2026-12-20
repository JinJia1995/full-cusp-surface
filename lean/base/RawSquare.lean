import Equivalence

/-!
# The five raw errors

The normal state equation contributes one vector. The compatibility,
slope and transverse evolution equations contribute three arrays. The
last scalar is the spacing equation. Each entry is counted once.
-/

namespace Cusp.StripNorm
open Equivalence

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (u : Column.Errors ι E)

noncomputable def rawSquare : ℝ :=
  ‖u.v‖ ^ 2 + Equivalence.sq u.compat + Equivalence.sq u.k + Equivalence.sq u.w + u.j ^ 2

theorem rawSquare_nonneg : 0 ≤ rawSquare u :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonnegative _))
    (sq_nonnegative _)) (sq_nonnegative _)) (sq_nonneg _)

theorem rawSquare_v : ‖u.v‖ ^ 2 ≤ rawSquare u := by
  unfold rawSquare
  linarith only [sq_nonnegative u.compat, sq_nonnegative u.k, sq_nonnegative u.w, sq_nonneg u.j]

theorem rawSquare_compat : Equivalence.sq u.compat ≤ rawSquare u := by
  unfold rawSquare
  linarith only [sq_nonneg ‖u.v‖, sq_nonnegative u.k, sq_nonnegative u.w, sq_nonneg u.j]

theorem rawSquare_k : Equivalence.sq u.k ≤ rawSquare u := by
  unfold rawSquare
  linarith only [sq_nonneg ‖u.v‖, sq_nonnegative u.compat, sq_nonnegative u.w, sq_nonneg u.j]

theorem rawSquare_w : Equivalence.sq u.w ≤ rawSquare u := by
  unfold rawSquare
  linarith only [sq_nonneg ‖u.v‖, sq_nonnegative u.compat, sq_nonnegative u.k, sq_nonneg u.j]

theorem rawSquare_j : u.j ^ 2 ≤ rawSquare u := by
  unfold rawSquare
  linarith only [sq_nonneg ‖u.v‖, sq_nonnegative u.compat, sq_nonnegative u.k, sq_nonnegative u.w]

end Cusp.StripNorm
