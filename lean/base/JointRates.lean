import TopBalance
import LowBalance
import PhysicalRates

/-!
# From the two source estimates to the strip balances

The graph, the multiplier, the central set and all constants are fixed
throughout the interval. For each time the inputs below concern the
local coefficient bounds and the remaining sources. The rate
identities and the central integral are consequences.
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
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] {m : Measure Ω}
  {c R ε H₀ : ℝ} {k : Costs d N c R ε H₀} {F : ℝ → ℝ}
  {Jt : ℝ → Ω → ℝ} {center : Set Ω}

structure Estimates (m : Measure Ω) (center : Set Ω) (μ F : ℝ → ℝ)
    (e : κ → D) (t a : κ) (y : ι → κ) (X : ℝ → Ω → D)
    (q r : D → Q ι E) (φ ψ : D → ℝ) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (η : D → ℝ) (χ : Ω → ℝ)
    (l : D →L[ℝ] ℝ) (U : D → E) (A : E → E →L[ℝ] E) (U₀ : E)
    (f : Coercive.Family T E) (k : Costs d N c R ε H₀) (τ : ℝ) where
  h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)
  L : List κ → Ω → Coupling.Pieces ι E
  CB : ℝ
  CD : ℝ
  fixed : k.L = 2*CB + CD
  high : TopBudget m d N t (μ τ) CB CD
    (k.A * (μ τ ^ (-(4:ℝ)/5) * F τ ^ 2 + ε ^ 2)) (topJets e t a y b q r φ ψ S χ X τ h L)
  multiplier : MultiplierSetup f center e t a q b S η χ (X τ) k.ν
  low : LowBudget m d N t (μ τ) k.ν k.c₀ k.A₀ k.G k.δ k.D₀
    (μ τ ^ (-(3:ℝ)/5) * F τ ^ 2) (k.B * (μ τ ^ (-(9:ℝ)/10) * F τ ^ 2 + ε ^ 2))
    (fun z => lowColumns e t a y b q r φ ψ S (X τ z) k.ν ((multiplier.data h).points e t a y b q r (X τ) z))

variable [CompactSpace T] [FiniteDimensional ℝ E]

def Estimates.lower (g : Estimates m center μ F e t a y X q r φ ψ b S η χ l U A U₀ f k τ)
    (w : ChartPatch e t X q r φ ψ b S η χ t₀ t₁) (ht : τ ∈ Icc t₀ t₁)
    (hc : MeasurableSet center) (gap : k.cM = f.cM) (hm : 0 ≤ μ τ) :
    {v : Balances.Lower m (lowWords κ N) (lowPower d t) (w.word N) τ (μ τ)
      k.c₀ k.cM k.A₀ k.G k.ν k.δ k.D₀ (μ τ ^ (-(3:ℝ)/5) * F τ ^ 2)
      (k.B * (μ τ ^ (-(9:ℝ)/10) * F τ ^ 2 + ε ^ 2)) //
      centralMass m center μ d N e t X q r b S τ =
        (∫ z, v.x z ^ 2 ∂m) + (∫ z, v.y z ^ 2 ∂m)} := by
  rw [gap]
  let p := (g.multiplier.data g.h).points e t a y b q r (X τ)
  have link := g.multiplier.links g.h (zero_lt_one.trans_le k.param.nu_large)
  refine ⟨w.lower ht g.h p link (fun _ => rfl) hm
    (zero_le_one.trans k.param.nu_large) k.hc₀.le g.low,?_⟩
  have h := central_graph (center := center) g.h p link (fun _ => rfl) ψ N
  exact (h.integral (X := X) (τ := τ) (μ := μ) d t hm hc g.low.ix g.low.iy).symm

def ChartPatch.rates (w : ChartPatch e t X q r φ ψ b S η χ t₀ t₁)
    (hc : MeasurableSet center) (gap : k.cM = f.cM)
    (hm : ∀ τ ∈ Ico t₀ t₁, 0 ≤ μ τ)
    (hs : ∀ s ∈ Icc t₀ t₁, ∀ z, (q (X s z)).2.1.1 = J s z)
    (hv : ∀ τ ∈ Ico t₀ t₁, ∀ z, HasDerivAt (fun s => J s z) (Jt τ z) τ)
    (g : ∀ τ ∈ Ico t₀ t₁, Estimates m center μ F e t a y X q r φ ψ b S η χ l U A U₀ f k τ) :
    Rates m μ F (centralMass m center μ d N e t X q r b S) J Jt t (w.word N) k where
  high τ ht := by
    let u := g τ ht
    rw [u.fixed]
    exact w.high ht u.h hs (hv τ ht) u.L u.high
  low τ ht := ((g τ ht).lower w ⟨ht.1,ht.2.le⟩ hc gap (hm τ ht)).val
  central τ ht := ((g τ ht).lower w ⟨ht.1,ht.2.le⟩ hc gap (hm τ ht)).property

end
end Cusp.StripNorm
