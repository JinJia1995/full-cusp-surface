import EulerSymbols
import EulerNormal

/-!
# Smoothness of the acoustic symbols

The square of the length of the graph normal is one plus a sum of
squares. Its square root and reciprocal are therefore smooth at every
slope. The other operations in the acoustic symbols are sums, products
and scalar multiples of smooth functions.
-/
namespace Cusp.Euler
open Cartesian
open scoped ContDiff

theorem len_smooth (n : ℕ) : ContDiff ℝ ∞ (@len n) := by
  have square : ContDiff ℝ ∞ (fun k : Fin n → ℝ => 1 + ∑ i, (k i)^2) :=
    contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2)
  exact square.sqrt fun k => (len_sq k) ▸ (sq_pos_of_pos (len_pos k)).ne'

theorem normal_smooth (n : ℕ) : ContDiff ℝ ∞ (@normal n) := by
  unfold normal
  exact contDiff_const.sub (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const)

theorem speed_smooth (n : ℕ) (κ s : ℝ) : ContDiff ℝ ∞ (@speed n κ s) := by
  have state (i : Index n) : ContDiff ℝ ∞ (fun p : State n × (Fin n → ℝ) => p.1 i) :=
    (proj i).contDiff.comp contDiff_fst
  have slope (i : Fin n) : ContDiff ℝ ∞ (fun p : State n × (Fin n → ℝ) => p.2 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  unfold speed
  exact ((state (some 0)).sub (ContDiff.sum fun i _ => (slope i).mul (state (some i.succ)))).add
    ((contDiff_const.mul (contDiff_const.mul (state none))).mul ((len_smooth n).comp contDiff_snd))

theorem pol_smooth (n : ℕ) (s : ℝ) : ContDiff ℝ ∞ (@pol n s) := by
  have inverse := (len_smooth n).inv fun k => (len_pos k).ne'
  unfold pol
  exact contDiff_const.sub ((inverse.comp contDiff_snd).smul ((normal_smooth n).comp contDiff_snd))

theorem matrix_smooth (n : ℕ) (κ s : ℝ) : ContDiff ℝ ∞ (@matrix n κ s) := by
  have field (j : Fin (n+1)) :
      ContDiff ℝ ∞ (fun p : State n × (Fin n → ℝ) => C κ j p.1) :=
    (C_smooth κ j).comp contDiff_fst
  unfold matrix
  exact ((field 0).sub (ContDiff.sum fun i _ =>
    ((contDiff_apply ℝ ℝ i).comp contDiff_snd).smul (field i.succ))).sub
      ((speed_smooth n κ s).smul contDiff_const)

theorem regular {n : ℕ} (κ s : ℝ) (z : Frame.Q (Fin n) (State n)) :
    (symbols n κ s).RegularAt z :=
  ⟨(pol_smooth n s).contDiffAt,(speed_smooth n κ s).contDiffAt,
    (matrix_smooth n κ s).contDiffAt,fun i => (C_smooth κ i.succ).contDiffAt⟩

end Cusp.Euler
