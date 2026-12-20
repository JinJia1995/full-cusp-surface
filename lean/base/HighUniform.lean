import FrozenCost
import HighSquare
import FirstRange
import DefectBound
import TopBalance

/-!
# Fixing the singular coefficient before choosing the order

Only the bound B₁ on first derivatives and the compact set enter the
choice. Every graph, commutation order and cutoff use the same two
numbers P and CD. The signed integrals of the remaining terms still
depend on the full equations and the chosen order.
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
variable [Fintype κ] {P CD B₁ : ℝ}

structure HighRange (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (t a : κ) (y : ι → κ) (K : Set (Q ι E)) (B₁ P CD : ℝ) : Prop where
  derivative : FirstRange b K B₁ P
  linear : Frozen.Bounded b t a y K B₁ P
  flux : DefectBound b S K B₁ CD

theorem UniformTest.high_range [FiniteDimensional ℝ E] (g : UniformTest b S K M H)
    (hk : IsCompact K) (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (t a : κ) (y : ι → κ) (hB : 0 ≤ B₁) :
    ∃ P CD, HighRange b S t a y K B₁ P CD := by
  obtain ⟨p,hp⟩ := Frozen.bounded_exists hk g.regular t a y hB
  obtain ⟨P,hP,hf⟩ := firstRange_exists hk g.regular B₁ p
  obtain ⟨CD,_,hd⟩ := g.defect_bound hk hs hB
  exact ⟨P,CD,hf,fun w hw h => (hp w hw h).trans hP,hd⟩

variable [DecidableEq κ]

theorem HighRange.square (s : HighRange b S t a y K B₁ P CD) (g : UniformTest b S K M H)
    (h : AtPoint e t a y b q r φ l U A U₀ S x) (hk : q x ∈ K)
    (hj : (q x).2.1.1 ≤ 1) (hd : ∀ i, ‖directional e i q x‖ ≤ B₁)
    (ψ : D → ℝ) (α : List κ) (ξ : ℝ) :
    let j := h.jet ψ α ξ (Frozen.rows e t a y b q r x α)
    Coupling.square j.A j.lz j.lb ≤ localCost ι M H P ^ 2 *
      Coupling.square j.A (j.c.Z j.u) (Corrected.B j.c j.u) := by
  have v := s.derivative.at_graph h.graph hk hd t a y
  have hl := Frozen.pieces_bound (s.linear (Frozen.site e q x) hk hd)
    (b.coeff (q x)) (column (mixed e α (q - r) x))
  exact h.local_square g hk hj ψ α ξ _ s.derivative.one
    ⟨v.normal,v.speed,v.slope,v.polar,v.shift,v.transverse,v.dM,v.dC,v.dV⟩
    v.dR v.dJ hl.1 hl.2.1 hl.2.2

def localRows (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (Y : Ω → D) (α : List κ) (z : Ω) :=
  Frozen.rows e t a y b q r (Y z) α

variable [MeasurableSpace Ω] {m : Measure Ω} {ρ err : ℝ}

structure TopRest (m : Measure Ω) (d N : ℕ) (t : κ) (ρ err : ℝ)
    (u : List κ → Ω → TopTest.Jet ι E) : Prop where
  integrable : ∀ α ∈ topWords κ N, Integrable (fun z => (u α z).rest) m
  total : Orders.weighted (topWords κ N) (topPower d N t) ρ
    (fun α => ∫ z, (u α z).rest ∂m) ≤ err

omit [TopologicalSpace Ω] in
theorem HighRange.budget (s : HighRange b S t a y K B₁ P CD) (g : UniformTest b S K M H)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (hk : ∀ z, q (X τ z) ∈ K) (hj : ∀ z, (q (X τ z)).2.1.1 ≤ 1)
    (hd : ∀ z i, ‖directional e i q (X τ z)‖ ≤ B₁)
    (hr : TopRest m d N t ρ err (topJets e t a y b q r φ ψ S χ X τ h
      (localRows e t a y b q r (X τ)))) :
    TopBudget m d N t ρ (localCost ι M H P) CD err (topJets e t a y b q r φ ψ S χ X τ h
      (localRows e t a y b q r (X τ))) :=
  ⟨localCost_pos ι M H P,fun α _ z => s.square g (h z) (hk z) (hj z) (hd z) ψ α (χ z),
    fun α _ z => (h z).defect s.flux (hk z) (hd z) ψ α (χ z) _,hr.integrable,hr.total⟩

end
end Cusp.StripNorm
