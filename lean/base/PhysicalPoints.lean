import GraphCompression

/-!
# Fixing the principal coefficients from physical data

A multiplier jet stores derivatives along two coordinate lines.
We take the two compression coefficients, the central indicator and
the cutoff directly from the graph and the prescribed spatial sets.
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
variable {center : Set Ω}

structure MultiplierData (f : Coercive.Family T E) (center : Set Ω) (χ : Ω → ℝ) where
  jet : Ω → LowTest.Jet f
  cutoff : ∀ z, center.indicator (fun _ => (1 : ℝ)) z ≤ χ z ^ 2
  normal : ∀ z, center.indicator (fun _ => (1 : ℝ)) z ≤ χ z ^ 2 * (jet z).ω'

namespace MultiplierData
variable (u : MultiplierData f center χ)

def points (e : κ → D) (t a : κ) (y : ι → κ)
    (b : Normal.Symbols ι E) (q r : D → Q ι E) (Y : Ω → D) (z : Ω) : LowTest.Point f where
  j := u.jet z
  χ := χ z
  θ := center.indicator (fun _ => 1) z
  lam := (b.model (q (Y z))).L (b.coeff (q (Y z))).R
  dy := TransportFlux.dy (lines e t a y b q r [] (Y z))
  mask := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  cutoff := u.cutoff z
  normal := u.normal z

omit [TopologicalSpace Ω] in
theorem drift_difference {Y : Ω → D} (z : Ω)
    (h : AtPoint e t a y b q r φ l U A U₀ S (Y z)) (α : List κ) :
    let v := u.points e t a y b q r Y z
    v.dy - v.lam = (b.coeff (q (Y z))).J * ((b.model (q (Y z))).L (b.coeff (q (Y z))).V -
      ∑ i, TransportFlux.dd (lines e t a y b q r α (Y z)) i) := by
  have hd := h.transverse_compression α
  exact sub_eq_of_eq_add (hd.trans (add_comm _ _))

end MultiplierData

end
end Cusp.StripNorm
