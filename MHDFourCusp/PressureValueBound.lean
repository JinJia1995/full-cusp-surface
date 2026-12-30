import MHDFourCusp.PressureComposition
import MHDFourCusp.PressureGeoIntegral

/-!
# The differentiated value equation in the chart energy

For the pair consisting of the physical value and the graph, the
equation has the form ∂ₜ(U,Φ) = F(state). The density already in the
energy pays for the single retained derivative of the state.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (UniformTest testedCost topWords lowPower)
open scoped ContDiff
open Cusp.Equivalence (Compare)
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

variable {B A : ℝ}

theorem mem_positive (hn : 0 < N) :
    α ∈ positive N ↔ 0 < α.length ∧ α.length ≤ N := by
  rw [positive,Finset.mem_union,lower,Finset.mem_erase,StripNorm.mem_topWords,
    ← List.length_pos_iff, StripNorm.mem_lowWords]
  omega

def localSize (b : Box) (q : Chart) (N : ℕ) (t : ℝ) (x : Point) :=
  1 + ∑ β ∈ positive N, w b q β t * raw q N β x

def valueCost (q : Chart) (K : Set Q) (N : ℕ) (A : ℝ) :=
  Products.Derivatives K N A (ValueRate.rhs (symbols q.e))

theorem finite_value (g : UniformTest (symbols q.e) Top.form K M H) (hc : IsCompact K)
    (N : ℕ) : ∃ A, valueCost q K N A :=
  Products.finite_cost hc (fun z hz => ValueRate.rhs_smooth (g.regular z hz)) N

def sliceSup (b : Box) (q : Chart) (N : ℕ) (B t : ℝ) :=
  ∀ z ∈ Icc b.lo b.hi, Products.Sup N (μ b q t) B (state q) (event t z)

theorem square_weight (hp : 0 < μ b q t) (α : Word) :
    w b q α t = (μ b q t ^ Products.power α)^2 := by
  rw [w,lowPower,Top.count_eq,two_mul,Real.rpow_add hp,sq]
  rfl

theorem major (hs : Smooth q x) (hj : q.J x ≤ 1) (hp : 0 < μ b q t) (ho : μ b q t ≤ 1)
    (hn : 0 < N) (ha : Products.Sup N (μ b q t) B (state q) x) :
    Products.Major N (μ b q t) B (√(q.J x)) (√(localSize b q N t x)) (state q) x := by
  have hf : ∀ β ∈ positive N, 0 ≤ w b q β t * raw q N β x :=
    fun β _ => mul_nonneg (Real.rpow_pos_of_pos hp _).le (raw_pos hs N β)
  have hl : 1 ≤ localSize b q N t x := le_add_of_nonneg_right (Finset.sum_nonneg hf)
  refine ⟨ha,hp,ho,Real.sqrt_nonneg _,Real.sqrt_le_one.mpr hj,
    Real.one_le_sqrt.mpr hl,fun β he hh => ?_⟩
  have hβ := (mem_positive (α := β) hn).mpr ⟨he,hh⟩
  have hu : w b q β t * raw q N β x ≤ localSize b q N t x :=
    (Finset.single_le_sum (f := fun i => w b q i t * raw q N i x) hf hβ).trans
      (le_add_of_nonneg_left zero_le_one)
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (zero_le_one.trans hl), mul_pow,mul_pow,
    Real.sq_sqrt hs.valid.positive.le,← square_weight hp,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (raw_controls hs hj N β)
    (Real.rpow_pos_of_pos hp _).le).trans hu

theorem value_bound (hs : Smooth q x) (hj : q.J x ≤ 1) (hp : 0 < μ b q t)
    (ho : μ b q t ≤ 1) (hn : 0 < N) (ha : Products.Sup N (μ b q t) B (state q) x)
    (hv : valueCost q K N A) (hk : state q x ∈ K) (hα : α ∈ positive N) :
    w b q α t * Top.valueSq q α x ≤ (Products.cost N A B)^2 * localSize b q N t x := by
  have hh := major hs hj hp ho hn ha
  obtain ⟨h₀,h₁⟩ := (mem_positive hn).mp hα
  have he := Products.composition hh hs.packed hv hk h₀ h₁
  have hw := Real.rpow_pos_of_pos hp (Products.power α)
  have hl : 0 ≤ localSize b q N t x := by
    exact zero_le_one.trans (Real.one_le_sqrt.mp hh.base)
  have hu := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hl,Real.sq_sqrt hs.valid.positive.le,
    ← square_weight hp,mul_assoc] at hu
  exact hu

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
