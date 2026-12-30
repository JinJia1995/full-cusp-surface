import MHDFourCusp.TiltedMovingReplay
import MHDFourCusp.TiltedLowerWordRecovery

/-!
# Lower orders without a transverse inverse spacing summand

Only the true top order uses the corrected B column. In the descent
all retained orders instead use the Z and Y tests. We therefore use
the same lower density at every order and verify the conversion back
to physical and normalized jets with that density.
-/
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

def plainRaw (q : Chart) (F : Point → Point) (ε : ℝ) (N : ℕ) (α : Word) (x : Point) :=
  StripNorm.density (N+1) α.length (q.J (F x)) (SmallDensity.scaled ε (pulledStateJet q F α x))
    (pulledPositionJet q F α x)

def plainDensity (q : Chart) (F : Point → Point) (ε : ℝ) (N : ℕ) (m : ℝ) (x : Point) :=
  ∑ α ∈ Hierarchy.positive N, m^(2 * power α) * plainRaw q F ε N α x

def plainSize (q : Chart) (F : Point → Point) (ε : ℝ) (N : ℕ) (m : ℝ) (x : Point) :=
  Real.sqrt (plainDensity q F ε N m x)

theorem word_bound {N : ℕ} {α : Word} (hα : α ∈ Hierarchy.positive N) : α.length ≤ N := by
  rcases Finset.mem_union.mp hα with h|h
  · exact (StripNorm.mem_lowWords.mp (Finset.mem_erase.mp h).2).le
  · exact (StripNorm.mem_topWords.mp h).le

theorem plain_eq (q : Chart) (F : Point → Point) (ε : ℝ) (N : ℕ) (α : Word) (x : Point)
    (h : α.length ≤ N) :
    let z := SmallDensity.scaled ε (pulledStateJet q F α x)
    plainRaw q F ε N α x = StripNorm.base z (pulledPositionJet q F α x)
      + q.J (F x) * StripNorm.state z := by
  intro z
  rw [plainRaw,StripNorm.density,if_neg (by omega),add_zero]

theorem plain_le (q : Chart) (F : Point → Point) (ε : ℝ) (N : ℕ) (x : Point)
    {m : ℝ} (hm : 0 ≤ m) (hJ : 0 ≤ q.J (F x)) :
    plainDensity q F ε N m x ≤ pulledScaledDensity q F ε N m x := by
  refine Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm _)
  rw [plain_eq _ _ _ _ _ _ (word_bound hα),pulledScaledRaw,StripNorm.density]
  apply le_add_of_nonneg_right
  split
  · exact div_nonneg (Equivalence.sq_nonnegative _) hJ
  · exact le_rfl

theorem plain_geometry_and_state (q : Chart) (F : Point → Point) (ε : ℝ) (x : Point)
    {N : ℕ} {m : ℝ} {α : Word} (hm : 0 < m) (hJ : 0 ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (ha : 0 < α.length) (hN : α.length ≤ N) :
    m^power α * ‖SmallDensity.scaled ε (pulledStateJet q F α x) -
      Frame.πH (Fin 2) State (SmallDensity.scaled ε (pulledStateJet q F α x))‖
        ≤ plainSize q F ε N m x ∧
    m^power α * (Real.sqrt (q.J (F x)) * ‖SmallDensity.scaled ε (pulledStateJet q F α x)‖)
        ≤ plainSize q F ε N m x := by
  have hn (β : Word) : 0 ≤ m^(2 * power β) * plainRaw q F ε N β x :=
    mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ))
  have hden : 0 ≤ plainDensity q F ε N m x := Finset.sum_nonneg fun β _ => hn β
  have one : m^(2*power α) * plainRaw q F ε N α x ≤ plainDensity q F ε N m x :=
    Finset.single_le_sum (f := fun β => m^(2*power β) * plainRaw q F ε N β x)
      (fun β _ => hn β) (positive_mem ha hN)
  have hw := (Real.rpow_pos_of_pos hm (power α)).le
  constructor
  · apply (Real.le_sqrt (mul_nonneg hw (norm_nonneg _)) hden).mpr
    rw [mul_pow,sq_weight hm.le]
    refine (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm.le _)).trans one
    have hg := StripNorm.geometry_sq (SmallDensity.scaled ε (pulledStateJet q F α x))
      (pulledPositionJet q F α x)
    rw [Frame.complement] at hg ⊢
    exact hg.trans (StripNorm.base_le _ _ hJ)
  · apply (Real.le_sqrt (mul_nonneg hw (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) hden).mpr
    rw [mul_pow,sq_weight hm.le,mul_pow,Real.sq_sqrt hJ]
    exact (mul_le_mul_of_nonneg_left (StripNorm.full_sq _ _ hJ hJ1)
      (Real.rpow_nonneg hm.le _)).trans one

theorem plain_word_recovery : ∀
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L : ℝ} {K : Set Q}
    (_hm : 0 < m) (_he : 0 < ε) (_he₁ : ε ≤ 1) (_heq : q.e = e.scaled ε)
    (_hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (_hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (_hα : 0 < α.length) (_hN : α.length ≤ N) (_ht : t dt = 1)
    (_hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (_hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (_hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (_hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    let a := lowerClockSlope t g x
    let T := lowerTiltedMass G W p a
    let S := plainSize q F ε N m x
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    0 ≤ T ∧
    m ^ power α * ‖(jet α z x).2.2‖ ≤
      lowerWordCost M L * (m ^ power α * Real.sqrt T + S) ∧
    m ^ power α * (ε * ‖jet α zN x‖) ≤
      lowerWordCost M L * (m ^ power α * Real.sqrt T + S) :=
  rechecked_proof entrance_lower_word_recovery replacing
    [pulledScaledSize,pulled_scaled_geometry_and_state]
    with [plainSize,plain_geometry_and_state]

theorem plain_state_tame : ∀
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L U : ℝ} {K : Set Q}
    (_hm : 0 < m) (_he : 0 < ε) (_he₁ : ε ≤ 1) (_heq : q.e = e.scaled ε)
    (_hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (_hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (_hU : 1 ≤ U) (_ht : t dt = 1)
    (_hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (_hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (_hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (_hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x),
    let F := affineClock t d₀ g
    let p := F x
    let zN := LowerMatrix.normalized ε ∘ state q ∘ F
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let a := lowerClockSlope t g x
    let H₀ := lowerWordMass q t d₀ g cut ν x N m
    let S := plainSize q F ε N m x
    let B := lowerWordCost M L * (Real.sqrt H₀ + S)
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    Tame (N-1) m (B/ε) U zN x :=
  rechecked_proof entrance_lower_state_tame replacing
    [pulledScaledSize,pulledScaledDensity,entrance_lower_word_recovery]
    with [plainSize,plainDensity,plain_word_recovery]

#print axioms plain_le
#print axioms plain_geometry_and_state
#print axioms plain_word_recovery
#print axioms plain_state_tame
end MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
end

