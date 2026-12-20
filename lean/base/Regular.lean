import Continuation

/-!
# Estimates on the interval of positive spacing

The two local balances and the comparison of the full and truncated
energies are required on each closed prefix on which the temporary
bounds hold. The norms themselves are fixed throughout. The right
derivative of the minimum is recovered from the spatial slab.
-/
namespace Cusp.Regular
open Set MeasureTheory Spatial Orders Absorption Balances Integrated
noncomputable section

variable {Z ι κ : Type*} [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {m : Measure Z} [IsFiniteMeasure m]
  {F μ : ℝ → ℝ} {a b c R : ℝ}

/-- All data in the conditional estimate. The last scalar inequality
involves the initial size and the chosen constants alone. -/
structure Segment (m : Measure Z) (ι κ : Type*) (F μ : ℝ → ℝ) (a b c R : ℝ) where
  S : Finset ι
  T : Finset κ
  d : ℕ
  p : ι → ℝ
  γ : κ → ℝ
  f : ι → Density Z a b
  g : κ → Density Z a b
  J : ℝ → Z → ℝ
  D : ℝ → Z → ℝ
  N : ℝ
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
  ε : ℝ
  A : ℝ
  B : ℝ
  K : ℝ
  C : ℝ
  param : Closure.Admissible c₀ cM D₀ M radius (cost A₀ G ζ) ζ ν δ
  hc₀ : 0 < c₀
  order : a ≤ b
  hc : 0 < c
  hL : 0 ≤ L
  slab : Spacing.Slab J D μ a b
  init : μ a ≤ 1
  pos : ∀ t ∈ Icc a b, ∀ z, 0 < J t z
  fall : ∀ t ∈ Ico a b, ∀ z, D t z ≤ -c
  ratio : ∀ t ∈ Ico a b, ∀ z, -D t z ≤ (1+1/20)*c
  hA : 0 ≤ A
  hB : 0 ≤ B
  hK : 0 ≤ K
  hG : 0 < G
  hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ N
  hγ : ∀ i ∈ T, 0 ≤ γ i
  hN : 6/5 * Weights.s₀ d + L/(2*c) + 1 < 3/20 * N
  hf : ∀ t ∈ Icc a b, ∀ i ∈ S, ∀ z, 0 ≤ (f i).val t z
  hg : ∀ t ∈ Icc a b, ∀ i ∈ T, ∀ z, 0 ≤ (g i).val t z
  start : energy m S (fun i => Bootstrap.exponent d N (p i)) μ f a +
    energy m T γ μ g a ≤ C * ε^2
  cover : ∀ t ∈ Icc a b, Comparison m S T (fun i => Bootstrap.exponent d N (p i))
    γ f g t (μ t) K (F t) ε
  high : ∀ t ∈ Ico a b, Upper m S (fun i => Bootstrap.exponent d N (p i)) p f
    (J t) (D t) t (μ t) L (A*((μ t) ^ (-(4:ℝ)/5)*F t ^ 2 + ε^2))
  low : ∀ t ∈ Ico a b, Lower m T γ g t (μ t) c₀ cM A₀ G ν δ D₀
    ((μ t) ^ (-(3:ℝ)/5)*F t ^ 2) (B*((μ t) ^ (-(9:ℝ)/10)*F t ^ 2 + ε^2))
  P : ℝ → ℝ
  cp : ContinuousOn P (Icc a b)
  pp : ∀ t ∈ Icc a b, 0 ≤ P t
  ep : ∀ t, ∀ ht : t ∈ Ico a b, P t =
    (∫ z, (low t ht).x z ^ 2 ∂m) + (∫ z, (low t ht).y z ^ 2 ∂m)
  small : K * (Real.exp (10 * ((A+(B+ζ))*(K+1)) / c) * (C+1) * ε^2) ≤ R^2

namespace Segment

variable (s : Segment m ι κ F μ a b c R)

def top := energy m s.S (fun i => Bootstrap.exponent s.d s.N (s.p i)) μ s.f

def total (t : ℝ) := s.top t + energy m s.T s.γ μ s.g t

def spent (t : ℝ) := 2 * (c / μ t) * s.top t + min (s.c₀/2) 1 * s.P t

def bound := Real.exp (10 * ((s.A+(s.B+s.ζ))*(s.K+1)) / c) * (s.C+1) * s.ε^2

omit [BorelSpace Z] [IsFiniteMeasure m] in
include s in
theorem clock : Time.Clock μ a b c :=
  Spacing.clock s.slab s.order s.hc s.init s.pos s.fall

theorem estimate : s.total b + (∫ t in a..b, s.spent t) + s.ε^2 ≤ s.bound ∧
    F b ^ 2 ≤ R ^ 2 := by
  have h : s.total b + (∫ t in a..b, s.spent t) + s.ε^2 ≤ s.bound :=
    Dissipation.spacetime s.S s.T s.p s.γ s.f s.g F μ s.J s.D s.param s.hc₀
      s.order s.hc s.hL s.slab s.init s.pos s.fall s.ratio s.hA s.hB s.hK s.hG
      s.hp s.hγ s.hN s.hf s.hg s.start s.cover s.high s.low s.P s.cp s.pp s.ep
  have hI : 0 ≤ ∫ t in a..b, s.spent t := by
    apply intervalIntegral.integral_nonneg s.order
    intro t ht
    have hm := s.clock.pos t ht
    have hu : 0 ≤ s.top t := energy_pos m s.S _ μ s.f hm (s.hf t ht)
    have h₀ := s.hc₀
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg s.hc.le hm.le)) hu)
      (mul_nonneg (le_min (by positivity) zero_le_one) (s.pp t ht))
  have hE : s.total b + s.ε^2 ≤ s.bound :=
    (add_le_add (le_add_of_nonneg_right hI) le_rfl).trans h
  exact ⟨h,(Integrated.compare s.hK (s.cover b ⟨s.order,le_rfl⟩)).trans
    ((mul_le_mul_of_nonneg_left hE s.hK).trans s.small)⟩

omit [BorelSpace Z] [IsFiniteMeasure m] in
include s in
/-- The Lipschitz estimate uses the speed at an active label and has
no factor depending on the number of minimizers. -/
theorem spacing_drop {u : ℝ} (hu : u ∈ Icc a b) :
    μ u - μ b ≤ ((1+1/20)*c) * (b-u) := by
  let L := (1+1/20)*c
  have h := Time.nonincrease (u := fun t => -μ t - L*t) hu.2
    ((s.clock.cont.mono (Icc_subset_Icc_left hu.1)).neg.sub
      (continuousOn_const.mul continuousOn_id)) (by
      intro t ht
      have ht' : t ∈ Ico a b := ⟨hu.1.trans ht.1,ht.2⟩
      obtain ⟨z,_,_,dh⟩ := Spacing.minimum_right_derivative s.slab ht'
      have dl := ((hasDerivAt_id' t).const_mul L).hasDerivWithinAt (s := Ici t)
      refine ⟨_,dh.neg.sub dl,?_⟩
      rw [mul_one]
      exact sub_nonpos.mpr (s.ratio t ht' z))
  change -μ b - L*b ≤ -μ u - L*u at h
  unfold L at h
  linarith only [h]

end Segment

/-- The low derivative hypothesis is on each scalar evaluation, for
example a coordinate of a derivative at a fixed label. The maximum H
itself is never differentiated. -/
theorem close {σ : Type*} (F H μ : ℝ → ℝ) (U : σ → ℝ → ℝ)
    {r L I : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (sF : R ≤ 1/2) (sH : I + 2*(L*R)/c ≤ r/2)
    (cf : ContinuousOn F (Icc a b)) (ch : ContinuousOn H (Icc a b))
    (fa : |F a| < 1) (ha : H a < r) (ua : ∀ k, |U k a| ≤ I)
    (cu : ∀ k, ContinuousOn (U k) (Icc a b))
    (env : ∀ t ∈ Icc a b, ∀ C, (∀ k, |U k t| ≤ C) → H t ≤ C)
    (data : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, |F s| ≤ 1 ∧ H s ≤ r) →
      Nonempty (Segment m ι κ F μ a t c R) ∧
      ∀ k, ∀ s ∈ Ico a t, ∃ d, HasDerivWithinAt (U k) d (Ici s) s ∧
        |d| ≤ L * |F s| * μ s ^ (-(1:ℝ)/2)) :
    (∀ t ∈ Icc a b, |F t| ≤ R ∧ H t ≤ I + 2*(L*R)/c) ∧
    ∀ t ∈ Icc a b, ∀ u ∈ Icc a t, ∀ k, |U k t - U k u| ≤
      (2*(L*R)/c) * Real.sqrt (((1+1/20)*c) * (t-u)) := by
  have improved := Continuation.close F H μ U hr hR hL sF sH cf ch fa ha ua cu env (by
    intro t ht h
    obtain ⟨⟨s⟩,d⟩ := data t ht h
    exact ⟨s.clock,s.estimate.2,d⟩)
  refine ⟨improved,?_⟩
  intro t ht u hu k
  obtain ⟨⟨v⟩,d⟩ := data t ht (by
    intro s hs
    obtain ⟨hf,hh⟩ := improved s ⟨hs.1,hs.2.trans ht.2⟩
    exact ⟨by linarith,by linarith⟩)
  have w : Time.Clock μ u t c :=
    ⟨hu.2,v.hc,v.clock.cont.mono (Icc_subset_Icc_left hu.1),
      fun s hs => v.clock.pos s ⟨hu.1.trans hs.1,hs.2⟩,
      Hierarchy.clock_le_one v.clock hu,
      fun s hs => v.clock.falls s ⟨hu.1.trans hs.1,hs.2⟩⟩
  refine Continuation.half_holder w (mul_nonneg hL hR)
    ((cu k).mono (Icc_subset_Icc hu.1 ht.2)) ?_ (v.spacing_drop hu)
  intro s hs
  obtain ⟨y,dy,hy⟩ := d k s ⟨hu.1.trans hs.1,hs.2⟩
  have h := (improved s ⟨hu.1.trans hs.1,hs.2.le.trans ht.2⟩).1
  exact ⟨y,dy,hy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h hL)
    (Real.rpow_nonneg (w.pos s (Ico_subset_Icc_self hs)).le _))⟩

end
end Cusp.Regular
