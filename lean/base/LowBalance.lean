import LowMatch
import CentralSplit
import OrderBalance

/-!
# The lower order balance and the central integral

The normal operator in the multiplier family is the one in the
unprojected square. The sum of the two projected masses is therefore
the central mass of the physical graph. Only the integrated sum needs
to be continuous in time.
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
open Column
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {ν : ℝ} {p : LowTest.Point f}
variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] {m : Measure Ω}
    {c₀ A₀ G₀ δ D₀ U₁ W₁ ρ : ℝ} {center : Set Ω}

structure LowBudget (m : Measure Ω) (d N : ℕ) (t : κ)
    (ρ ν c₀ A₀ G₀ δ D₀ U₁ W₁ : ℝ) (v : Ω → LowTest.Columns f (List κ)) where
  u : Ω → ℝ
  rest : Ω → ℝ
  compression : ∀ z, (v z).p.lam ≤ -c₀
  point : ∀ z, (v z).errors (lowWords κ N) (lowPower d t) ρ ν ≤
    D₀ * ν * δ * (((v z).x (lowWords κ N) (lowPower d t) ρ)^2 + ((v z).y (lowWords κ N) (lowPower d t) ρ)^2) +
      A₀ * (((v z).x (lowWords κ N) (lowPower d t) ρ)^2 + ((v z).x (lowWords κ N) (lowPower d t) ρ) * ((v z).y (lowWords κ N) (lowPower d t) ρ)) +
        ((v z).x (lowWords κ N) (lowPower d t) ρ) * u z + rest z
  ix : Integrable (fun z => ((v z).x (lowWords κ N) (lowPower d t) ρ)^2) m
  iy : Integrable (fun z => ((v z).y (lowWords κ N) (lowPower d t) ρ)^2) m
  iu : Integrable (fun z => u z ^ 2) m
  ir : Integrable rest m
  source : (∫ z, u z ^ 2 ∂m) ≤ G₀ * ((∫ z, ((v z).x (lowWords κ N) (lowPower d t) ρ)^2 ∂m) + (∫ z, ((v z).y (lowWords κ N) (lowPower d t) ρ)^2 ∂m) + U₁)
  total : (∫ z, rest z ∂m) ≤ W₁

omit [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [TopologicalSpace Ω] in
theorem central_graph (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (p : Ω → LowTest.Point f) (g : ∀ z, LowLink e t a y b q r S η (X τ z) ν (p z))
    (mask : ∀ z, (p z).θ = center.indicator (fun _ => 1) z) (ψ : D → ℝ) (N : ℕ) :
    CentralMatch center N e (X τ) q r b S (fun z => lowColumns e t a y b q r φ ψ S (X τ z) ν (p z)) := by
  refine ⟨mask,fun z _ => (g z).center.2.1,fun _ _ _ _ => rfl,?_⟩
  intro z _ α _
  exact low_Y_sq e t a y b q r φ ψ S (X τ z) ν (p z) (h z).nonneg α

variable [CompactSpace T] [FiniteDimensional ℝ E]

def ChartPatch.lower (w : ChartPatch e t X q r φ ψ b S η χ t₀ t₁)
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (p : Ω → LowTest.Point f) (g : ∀ z, LowLink e t a y b q r S η (X τ z) ν (p z))
    (hχ : ∀ z, χ z = (p z).χ)
    (hr : 0 ≤ ρ) (hν : 0 ≤ ν) (hc : 0 ≤ c₀)
    (k : LowBudget m d N t ρ ν c₀ A₀ G₀ δ D₀ U₁ W₁ (fun z => lowColumns e t a y b q r φ ψ S (X τ z) ν (p z))) :
    Balances.Lower m (lowWords κ N) (lowPower d t) (w.word N) τ ρ
      c₀ f.cM A₀ G₀ ν δ D₀ U₁ W₁ :=
  LowTest.toLower (fun z => lowColumns e t a y b q r φ ψ S (X τ z) ν (p z)) k.u k.rest hr hν hc k.compression
    (fun z α ha => w.low ht z (h z) (g z) (hχ z) α (mem_lowWords.mp ha))
    k.point k.ix k.iy k.iu k.ir k.source k.total

end
end Cusp.StripNorm
