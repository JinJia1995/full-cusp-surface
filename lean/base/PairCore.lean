import LowerRows
import LowMatch

/-!
# The source that carries no factor of the spacing

The function qField is the vector Q before multiplication by the
normal matrix. The central integrals do not use the test multiplier.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set Column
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
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {k : Costs d N c R ε (testedCost M H)} {P CD B₀ L jδ : ℝ}

def qField (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (α : List κ) (x : D) : E :=
  let c := b.coeff (q x)
  c.Q (rowError c (lineData e t a y q r α x))
    (column (mixed e α (q-r) x)) (lineChange e t a y b q x)

def mqField (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (S : Q ι E → LocalEnergy.Form E)
    (η : D → ℝ) (α : List κ) (x : D) : ℝ :=
  let c := b.coeff (q x)
  lowerMQ c (S (q x)) (η x) (column (mixed e α (q-r) x))
    (rowError c (lineData e t a y q r α x)) (lineChange e t a y b q x)

def zyField (e : κ → D) (b : Normal.Symbols ι E) (q r : D → Q ι E)
    (S : Q ι E → LocalEnergy.Form E) (α : List κ) (x : D) : ℝ :=
  let c := b.coeff (q x)
  let u := column (mixed e α (q-r) x)
  S (q x) (c.Z u) (c.Z u) + TransportFlux.square c u (S (q x))

def coreQ (center : Set Ω) (d N : ℕ) (ρ : ℝ) (e : κ → D) (t a : κ) (y : ι → κ)
    (b : Normal.Symbols ι E) (q r : D → Q ι E) (Y : Ω → D) (z : Ω) : ℝ :=
  center.indicator (fun v => Orders.weighted (lowWords κ N) (lowPower d t) ρ
    (fun α => ‖qField e t a y b q r α (Y v)‖^2)) z

def coreZY (center : Set Ω) (d N : ℕ) (ρ : ℝ) (e : κ → D) (t : κ)
    (b : Normal.Symbols ι E) (q r : D → Q ι E) (S : Q ι E → LocalEnergy.Form E)
    (Y : Ω → D) (z : Ω) : ℝ :=
  center.indicator (fun v => Orders.weighted (lowWords κ N) (lowPower d t) ρ
    (fun α => zyField e b q r S α (Y v))) z

end
end Cusp.StripNorm
