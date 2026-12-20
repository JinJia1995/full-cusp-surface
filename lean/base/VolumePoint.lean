import GraphMass
import ValueSquare
import GeoSourceBound
import GeoDivergence

/-!
# The volume contribution of the value and geometric columns

Adding back the divergence of both sets of columns leaves precisely
three summands. The two half-power losses are bounded by the same
four-fifths power used for the source pairing.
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

def volumeMajor (μ K R G d v r : ℝ) :=
  μ ^ (-(4:ℝ)/5) * ((1 + K + R) * d + 2 * v) + μ ^ ((4:ℝ)/5) * G * r

theorem volume_point {μ K R G d v r b x y z χ : ℝ}
    (hm : 0 < μ) (hi : μ ≤ 1) (hR : 0 ≤ R)
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hb : b ≤ K * d) (hc : χ^2 ≤ 1)
    (hx : |x| ≤ μ ^ (-(1:ℝ)/2) * (d + 2*v))
    (hy : |y| ≤ μ ^ (-(4:ℝ)/5) * b + μ ^ ((4:ℝ)/5) * G * r)
    (hz : |z| ≤ R * μ ^ (-(1:ℝ)/2) * d) :
    |χ^2 * (x+y+z)| ≤ volumeMajor μ K R G d v r := by
  have hp : μ ^ (-(1:ℝ)/2) ≤ μ ^ (-(4:ℝ)/5) :=
    Real.rpow_le_rpow_of_exponent_ge hm hi (by norm_num)
  have hx' := hx.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  have hz' := hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hR) hd)
  have hy' := hy.trans (add_le_add (mul_le_mul_of_nonneg_left hb
    (Real.rpow_pos_of_pos hm _).le) le_rfl)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ((abs_add_le _ _).trans ?_)
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hx' hy')) hz').trans_eq ?_
  unfold volumeMajor
  ring

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

set_option maxHeartbeats 600000 in
omit [Fintype κ] [DecidableEq κ] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] [Nonempty Ω] in
theorem graph_volume_point (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (hp : ContDiff ℝ ∞ ψ) (hr : ∀ z, ValueRate.Equations e t b r ψ (X τ z))
    (hR : 0 ≤ R) (α : List κ) (z : Ω)
    (hc : let x := X τ z
      let c := b.coeff (q x)
      let u := column (mixed e α (q-r) x)
      let Δ := lineVariation e t a y b q x
      let P := GeoFlux.forms c (S (q x)) (lines e t a y b q r α x) (lineSymm e t a y S q x)
      |GeoFlux.coefficients P c Δ u| ≤ R * μ τ ^ (-(1:ℝ)/2) *
        density N α.length (J τ z) (mixed e α (q-r) (X τ z))
        (mixed e α (φ-ψ) (X τ z))) :
    |χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))| ≤
      volumeMajor (μ τ) (testedCost M H) R (geoSourceCost ι M H)
        (density N α.length (J τ z) (mixed e α (q-r) (X τ z))
        (mixed e α (φ-ψ) (X τ z)))
        (J τ z * ‖mixed e α
        ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) (X τ z)‖^2)
        (rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z)))) := by
  have hm := w.slab.pos τ ht
  have hl := w.slab.lower τ ht z
  have hi := w.slab.upper τ ht z
  have hj := (w.slab.jpos τ ht z).le
  have hv := (h z).value_square hp (hr z) w.norm α N hm hl
  have hs := w.test.geo_source_bound (mixed e α (q-r) (X τ z))
    (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z)))
    (w.here τ ht z) (h z).positive.le ((w.spacing τ ht z).trans_le hi) hm
  rw [w.remainder_identity ht h α z, sub_add_cancel]
  exact volume_point hm (hl.trans hi) hR
    ((base_nonneg _ _).trans (base_le _ _ hj)) (mul_nonneg hj (sq_nonneg _))
    (w.geometric_mass ht α z) (pow_le_one₀ (w.range z).1 (w.range z).2) hv hs hc

end Window
end
end Cusp.StripNorm
