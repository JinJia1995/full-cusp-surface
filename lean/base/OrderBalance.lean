import Regular
import SplitOrders

/-!
# One density indexed by all derivative words

The parameters are chosen once. Both ends of the order split use
the restriction of the same density and the same exponent formula.
In the regular segment the constant for the entrance energy is the
one used in the comparison at all later times.
-/
namespace Cusp.StripNorm
open Set MeasureTheory Spatial Orders Absorption Balances Integrated
noncomputable section

variable {Ω κ : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [DecidableEq κ] [Fintype κ] {m : Measure Ω} [IsFiniteMeasure m]
  {μ F P : ℝ → ℝ} {J D : ℝ → Ω → ℝ} {d N : ℕ} {t : κ} {a b τ c R ε K : ℝ}
  {f : List κ → Density Ω a b}

def timeCount (t : κ) (α : List κ) : ℝ := α.count t

def topPower (d N : ℕ) (t : κ) (α : List κ) := Bootstrap.exponent d N (timeCount t α)

def lowPower (d : ℕ) (t : κ) (α : List κ) := Bootstrap.exponent d α.length (timeCount t α)

def energySum (m : Measure Ω) (d N : ℕ) (t : κ) (μ : ℝ → ℝ)
    (f : List κ → Density Ω a b) (τ : ℝ) :=
  Orders.energy m (topWords κ N) (topPower d N t) μ f τ +
    Orders.energy m (lowWords κ N) (lowPower d t) μ f τ

structure Costs (d N : ℕ) (c R ε K : ℝ) where
  L : ℝ
  c₀ : ℝ
  cM : ℝ
  D₀ : ℝ
  M : ℝ
  radius : ℝ
  A₀ : ℝ
  G : ℝ
  ζ : ℝ
  ν : ℝ
  δ : ℝ
  A : ℝ
  B : ℝ
  param : Closure.Admissible c₀ cM D₀ M radius (cost A₀ G ζ) ζ ν δ
  hc₀ : 0 < c₀
  hL : 0 ≤ L
  hA : 0 ≤ A
  hB : 0 ≤ B
  hG : 0 < G
  hN : 6/5 * Weights.s₀ d + L/(2*c) + 1 < 3/20 * N
  small : K * (Real.exp (10 * ((A+(B+ζ))*(K+1)) / c) * (K+1) * ε^2) ≤ R^2

/-- The two estimates still needed after comparison. P measures the
unprojected central squares, before splitting off the polarization. -/
structure Rates (m : Measure Ω) (μ F P : ℝ → ℝ) (J D : ℝ → Ω → ℝ)
    (t : κ) (f : List κ → Density Ω a b) (k : Costs d N c R ε K) where
  high : ∀ τ ∈ Ico a b, Upper m (topWords κ N) (topPower d N t) (timeCount t) f
    (J τ) (D τ) τ (μ τ) k.L (k.A * (μ τ ^ (-(4:ℝ)/5) * F τ ^ 2 + ε ^ 2))
  low : ∀ τ ∈ Ico a b, Lower m (lowWords κ N) (lowPower d t) f τ (μ τ)
    k.c₀ k.cM k.A₀ k.G k.ν k.δ k.D₀ (μ τ ^ (-(3:ℝ)/5) * F τ ^ 2)
    (k.B * (μ τ ^ (-(9:ℝ)/10) * F τ ^ 2 + ε ^ 2))
  central : ∀ τ, ∀ ht : τ ∈ Ico a b, P τ =
    (∫ z, (low τ ht).x z ^ 2 ∂m) + (∫ z, (low τ ht).y z ^ 2 ∂m)

structure Matched (m : Measure Ω) (μ F : ℝ → ℝ) (d N : ℕ) (t : κ)
    (f : List κ → Density Ω a b) (K ε : ℝ) where
  one : 1 ≤ K
  nonneg : ∀ τ ∈ Icc a b, ∀ α : List κ, α.length ≤ N → ∀ z, 0 ≤ (f α).val τ z
  upper : ∀ τ ∈ Icc a b, energySum m d N t μ f τ ≤ K * F τ ^ 2
  entrance : F a ^ 2 ≤ ε ^ 2
  compare : ∀ τ ∈ Icc a b, Comparison m (topWords κ N) (lowWords κ N)
    (topPower d N t) (lowPower d t) f f τ (μ τ) K (F τ) ε

theorem Matched.lower (h : Matched m μ F d N t f K ε) (ht : τ ∈ Icc a b) :
    F τ ^ 2 ≤ K * (energySum m d N t μ f τ + ε ^ 2) :=
  Integrated.compare (zero_le_one.trans h.one) (h.compare τ ht)

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem Matched.start (h : Matched m μ F d N t f K ε) (hab : a ≤ b) :
    energySum m d N t μ f a ≤ K * ε ^ 2 :=
  (h.upper a ⟨le_rfl,hab⟩).trans
    (mul_le_mul_of_nonneg_left h.entrance (zero_le_one.trans h.one))

def Matched.segment (h : Matched m μ F d N t f K ε)
    (k : Costs d N c R ε K) (w : Rates m μ F P J D t f k)
    (hab : a ≤ b) (hc : 0 < c) (slab : Spacing.Slab J D μ a b) (init : μ a ≤ 1)
    (pos : ∀ τ ∈ Icc a b, ∀ z, 0 < J τ z)
    (fall : ∀ τ ∈ Ico a b, ∀ z, D τ z ≤ -c)
    (ratio : ∀ τ ∈ Ico a b, ∀ z, -D τ z ≤ (1+1/20)*c)
    (cp : ContinuousOn P (Icc a b)) (pp : ∀ τ ∈ Icc a b, 0 ≤ P τ) :
    Regular.Segment m (List κ) (List κ) F μ a b c R where
  S := topWords κ N
  T := lowWords κ N
  d := d
  p := timeCount t
  γ := lowPower d t
  f := f
  g := f
  J := J
  D := D
  N := N
  L := k.L
  c₀ := k.c₀
  cM := k.cM
  D₀ := k.D₀
  M := k.M
  radius := k.radius
  A₀ := k.A₀
  G := k.G
  ζ := k.ζ
  ν := k.ν
  δ := k.δ
  ε := ε
  A := k.A
  B := k.B
  K := K
  C := K
  param := k.param
  hc₀ := k.hc₀
  order := hab
  hc := hc
  hL := k.hL
  slab := slab
  init := init
  pos := pos
  fall := fall
  ratio := ratio
  hA := k.hA
  hB := k.hB
  hK := zero_le_one.trans h.one
  hG := k.hG
  hp _ ha := ⟨Nat.cast_nonneg _, Nat.cast_le.mpr
    (List.count_le_length.trans (mem_topWords.mp ha).le)⟩
  hγ _ _ := Weights.b_nonneg _ _ _
  hN := k.hN
  hf τ ht α ha := h.nonneg τ ht α (mem_topWords.mp ha).le
  hg τ ht α ha := h.nonneg τ ht α (mem_lowWords.mp ha).le
  start := h.start hab
  cover := h.compare
  high := w.high
  low := w.low
  P := P
  cp := cp
  pp := pp
  ep := w.central
  small := k.small

end
end Cusp.StripNorm
