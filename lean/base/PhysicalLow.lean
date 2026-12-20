import LowResidual
import LowSources
import CentralIntegrable
import PhysicalRates

/-!
# Lower budget on the physical graph

The drift, derivative of the normal matrix and multiplier error have
all been estimated before using the bound for the other terms. The
exterior spacing threshold jδ is common to the whole time interval.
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
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {k : Costs d N c R ε (testedCost M H)} {P CD B₀ L jδ : ℝ}

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)

set_option maxHeartbeats 950000 in
def physical_low (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (multiplier : MultiplierSetup f center e t a q b S η χ (X τ) k.ν)
    (hc : MeasurableSet center) (hL : 0 ≤ L) (hj : 0 < jδ)
    (hD : k.D₀ = LowTest.Point.errorConstant L H)
    (he : ∀ z, z ∉ center → jδ ≤ J τ z)
    (compress : ∀ z, (b.model (q (X τ z))).L (b.coeff (q (X τ z))).R ≤ -k.c₀)
    (drift : ∀ z, DriftBounds (b.coeff (q (X τ z))) (b.model (q (X τ z)))
      (lines e t a y b q r [] (X τ z)) L)
    (matrix : ∀ z, ((multiplier.data h).points e t a y b q r (X τ) z).ErrorBounds L H k.δ)
    (other : OtherSources m d N t (μ τ) (k.A₀ - 2 * L * H) k.G
    (μ τ ^ (-(3:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2)
    ((k.B - volumeCost ι L H k.ν k.δ jδ 1 * testedCost M H) *
      (μ τ ^ (-(9:ℝ)/10) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2 + ε^2))
      (fun z => lowColumns e t a y b q r φ ψ S (X τ z) k.ν
        ((multiplier.data h).points e t a y b q r (X τ) z))) :
    LowBudget m d N t (μ τ) k.ν k.c₀ k.A₀ k.G k.δ k.D₀
      (μ τ ^ (-(3:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2)
      (k.B * (μ τ ^ (-(9:ℝ)/10) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2 + ε^2))
      (fun z => lowColumns e t a y b q r φ ψ S (X τ z) k.ν
        ((multiplier.data h).points e t a y b q r (X τ) z)) := by
  let p := (multiplier.data h).points e t a y b q r (X τ)
  have hn := zero_lt_one.trans_le k.param.nu_large
  have hd := k.param.width_pos.le
  have link := multiplier.links h hn
  obtain ⟨ix,iy⟩ := w.central_integrable ht h p link hc (fun _ => rfl)
  obtain ⟨im,hm⟩ := w.low_mass ht h p link
  have hr := w.slab.pos τ ht
  let z₀ := Classical.arbitrary Ω
  have hi := (w.slab.lower τ ht z₀).trans (w.slab.upper τ ht z₀)
  have hK := zero_le_one.trans w.test.one
  refine other.budget (W := volumeCost ι L H k.ν k.δ jδ (μ τ))
    compress ?_ ix iy im (volume_allowance ι hL w.test.metric hn.le hd hj hr hi hK hm)
  intro z
  have hl : μ τ ≤ (b.coeff (q (X τ z))).J :=
    (w.slab.lower τ ht z).trans_eq (w.spacing τ ht z).symm
  have hu (hz : z ∉ center) : jδ ≤ (b.coeff (q (X τ z))).J :=
    (he z hz).trans_eq (w.spacing τ ht z).symm
  have hχ : χ z ^ 2 ≤ 1 := by
    rw [pow_two]
    exact (mul_le_of_le_one_right (w.range z).1 (w.range z).2).trans (w.range z).2
  rw [hD]
  exact (multiplier.data h).errors_le (X τ) z (h z) (link z) hr hl hχ hL (drift z)
    w.test.metric (matrix z) hn.le hd k.param.drift hj hu ψ d N

end Window
end
end Cusp.StripNorm
