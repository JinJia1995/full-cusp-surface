import PairCore
import FullBound

/-!
# Changing the integration weight on the lower order fields

A test density can vary with the slice. It is bounded above by
μ to the power 3/5 and costs at most twice the original squared
energy. Both bounds are imposed before selecting any central region.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Set
noncomputable section

variable {κ ι E D Ω T : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]

def coreInput (d N : ℕ) (ρ : ℝ) (e : κ → D) (t : κ)
    (q r : D → Q ι E) (Y : Ω → D) (z : Ω) : ℝ :=
  Orders.weighted (lowWords κ N) (lowPower d t) ρ
    (fun α => ‖mixed e α (q-r) (Y z)‖^2)

def coreOutput (d N : ℕ) (ρ : ℝ) (e : κ → D) (t a : κ) (y : ι → κ)
    (b : Normal.Symbols ι E) (q r : D → Q ι E) (Y : Ω → D) (z : Ω) : ℝ :=
  Orders.weighted (lowWords κ N) (lowPower d t) ρ
    (fun α => ‖qField e t a y b q r α (Y z)‖^2)

variable [TopologicalSpace Ω] [MeasurableSpace Ω]

structure Probe (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (e : κ → D) (t : κ)
    (X : T → Ω → D) (q r : T → D → Q ι E) where
  s : T
  η : Ω → ℝ
  cont : Continuous η
  lo : ∀ z, P.μ s ≤ η z
  hi : ∀ z, η z ≤ P.μ s ^ ((3:ℝ)/5)
  mass : (∫ z, η z * coreInput d N (P.μ s) e t (q s) (r s) (X s) z ∂m) ≤
    2 * (P.F s)^2

variable {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {q r : T → D → Q ι E}

def probeFamily (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (e : κ → D) (t : κ)
    (X : T → Ω → D) (q r : T → D → Q ι E) :
    Family (Probe m P d N e t X q r) Ω where
  μ u := P.μ u.s
  J u := u.η
  F u := P.F u.s
  pos u := P.pos u.s
  small u := P.small u.s
  cont u := u.cont
  lo u := u.lo
  hi u z := (u.hi z).trans (Real.rpow_le_one (P.pos u.s).le (P.small u.s) (by norm_num))
  nonneg u := P.nonneg u.s
  boot u := P.boot u.s

end
end Cusp.StripNorm
