import MHDFourCusp.RecoveryProductSquares

/-!
# From the Sobolev assumptions to the two-factor bounds

Use the same supremum assumptions as for the value equation. When
the shorter factor has order at least fourteen, two spatial
derivatives remain available below N. The half-power loss in
removing √J is included in the exponent of that factor.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box event)
open Top (Tube μ)
open Hierarchy (sliceSup)

def Slope (b : Box) (q : Chart) (S t : ℝ) :=
  ∀ z ∈ Icc b.lo b.hi, ∀ i : Index, i ≠ none →
    |step i q.J (event t z)| ≤ S * Real.sqrt (q.J (event t z))

variable {q : Chart} {N : ℕ} {m U S P t : ℝ} {x : Point} {α : Word}
  {K : Set Q} {u : State} {r R δ B M L C D c₀ : ℝ} {cut : ℝ → ℝ} {b : Box}

theorem sob_loss (h : 7 * Weights.sob 3 ≤ α.length) : Products.highLoss α ≤ low α := by
  norm_num [Weights.sob] at h
  have hn : (14:ℝ) ≤ α.length := by exact_mod_cast h
  have hn' : (0:ℝ) ≤ α.count none := Nat.cast_nonneg _
  rw [low]
  refine le_max_of_le_right ?_
  norm_num [Products.highLoss,Products.loss,Weights.sob,Weights.s₀,Weights.b,Weights.degree,degree]
  rw [max_def]
  split <;> linarith

theorem low_bound (ha : Products.Sup N m U (state q) x)
    (hr : ‖state q x‖ ≤ R) (hm : 0 < m) (hm' : m ≤ 1)
    (hα : 2 * α.length ≤ N + 1) (S : ℝ) :
    m ^ low α * ‖jet α (state q) x‖ ≤ max U (max R S) := by
  by_cases he : α = []
  · subst α
    have hz : low [] = 0 := by norm_num [low,degree,Weights.degree]
    rw [hz,Real.rpow_zero,one_mul]
    exact (hr.trans (le_max_left _ S)).trans (le_max_right _ _)
  have hp := List.length_pos_of_ne_nil he
  refine le_trans ?_ (le_max_left U _)
  rcases lt_or_ge α.length (7 * Weights.sob 3) with hl | hl
  · apply weaken hm hm' (show 0 ≤ low α from le_max_left _ _) (norm_nonneg _)
    rw [Real.rpow_zero,one_mul]
    exact ha.low α hp hl (by omega)
  apply weaken hm hm' (sob_loss hl) (norm_nonneg _)
  have hu := ha.high α hl (by norm_num [Weights.sob] at hl ⊢;omega)
  refine (mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos hm _).le).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hm,add_neg_cancel,Real.rpow_zero,mul_one]

theorem threshold (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (hα : α.length = N) : 1 ≤ power α := by
  rw [power_eq]
  have hd := degree_lo α
  rw [hα] at hd
  norm_num [Weights.s₀,Weights.sob] at hN
  exact le_max_of_le_right (by linarith)

theorem density_mass (h : Tube b q cut u r R D c₀) (ht : t ∈ Icc b.start b.stop)
    (N : ℕ) : b.Joint (density q N (μ b q t)) ∧
      b.mass (density q N (μ b q t)) t = Hierarchy.direct b q N t := by
  obtain ⟨hj,he⟩ := Hierarchy.sum_mass (Hierarchy.positive N)
    (fun β x => μ b q t ^ (2 * power β) * Hierarchy.raw q N β x)
    (fun β => (Hierarchy.raw_joint h N β).const_mul _) ht
  refine ⟨hj,he.trans ?_⟩
  simp only [b.mass_const_mul]
  rfl

theorem slice_data (h : Tube b q cut u r R D c₀) (ht : t ∈ Icc b.start b.stop)
    (ha : sliceSup b q N U t) (hs : Slope b q S t)
    {z : PressureEnergy.Space} (hz : z ∈ Icc b.lo b.hi) :
    Data q N (μ b q t) (max U (max R S)) (event t z) := by
  have hp := h.clock.pos t ht
  have hu := ha z hz
  exact ⟨⟨fun _ hα => low_bound hu (h.bounded t ht z hz) hp (h.mu_le_one ht) hα S,
    fun i hi => (hs z hz i hi).trans (mul_le_mul_of_nonneg_right
      ((le_max_right R S).trans (le_max_right _ _)) (Real.sqrt_nonneg _))⟩,
    h.smooth t ht z hz,hu.one.trans (le_max_left _ _),hp,h.toStrip.lower ht hz,
    h.upper t ht z hz⟩

theorem mass_le_direct (h : Tube b q cut u r R D c₀)
    (ht : t ∈ Icc b.start b.stop) {f : Point → ℝ} (hf : b.Joint f) {w c : ℝ}
    (he : ∀ z ∈ Icc b.lo b.hi, w * f (event t z) ≤ c * density q N (μ b q t) (event t z)) :
    w * b.mass f t ≤ c * Hierarchy.direct b q N t := by
  obtain ⟨hj,hm⟩ := density_mass h ht N
  have hh := Hierarchy.mass_at (hf.const_mul w) (hj.const_mul c) ht he
  rwa [b.mass_const_mul,b.mass_const_mul,hm] at hh

theorem adjusted_eq (b : Box) (q : Chart) (t : ℝ) (hα : α.length = N) :
    adjusted b q N α t = μ b q t ^ (2 * power α) * μ b q t ^ ((3:ℝ)/5) := by
  unfold power StripNorm.lowPower
  rw [hα]
  rfl

def errorCost (N : ℕ) (U P : ℝ) :=
  ((Hierarchy.positive N).card:ℝ) * (8 * rowCost N U P ^ 2)

theorem errorCost_nonneg (N : ℕ) (U P : ℝ) : 0 ≤ errorCost N U P := by
  unfold errorCost
  positivity

namespace Uniform
variable (a : Uniform q.e K N (max U (max R S)) P)
  (g : Bounds q.e u r R δ B M L C K) (h : Tube b q cut u r R D c₀)
include a g h

theorem at_slice (ht : t ∈ Icc b.start b.stop)
    (ha : sliceSup b q N U t) (hs : Slope b q S t)
    {z : PressureEnergy.Space} (hz : z ∈ Icc b.lo b.hi) :
    Coefficients q N (μ b q t) P (event t z) :=
  a rfl (g.in_domain (h.close t ht z hz) (h.bounded t ht z hz)) (slice_data h ht ha hs hz)

theorem error_mass (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t) (hα : α ∈ Hierarchy.positive N) :
    μ b q t ^ ((8:ℝ)/5) * (Hierarchy.w b q α t * b.mass (Hierarchy.sourceSq q α) t) ≤
      (8 * rowCost N (max U (max R S)) P ^ 2) * Hierarchy.direct b q N t := by
  obtain ⟨hn',hl⟩ := (Hierarchy.mem_positive (by omega : 0 < N)).mp hα
  rw [← mul_assoc]
  refine mass_le_direct h ht (Hierarchy.source_joint h α) ?_
  intro z hz
  exact (slice_data h ht ha hs hz).source_sq (a.at_slice g h ht ha hs hz) hn' hl

theorem error_sum (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ N)
    (ha : sliceSup b q N U t) (hs : Slope b q S t) :
    μ b q t ^ ((8:ℝ)/5) * Hierarchy.errorSum b q N t ≤
      errorCost N (max U (max R S)) P * Hierarchy.direct b q N t := by
  rw [Hierarchy.errorSum,Hierarchy.weighted,Finset.mul_sum]
  refine (Finset.sum_le_sum (fun α hα => a.error_mass g h ht hn ha hs hα)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,errorCost,← mul_assoc]

end Uniform
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
