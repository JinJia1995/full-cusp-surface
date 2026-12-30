import MHDFourCusp.TiltedMovingPlain
import MHDFourCusp.TiltedJointDamping

/-!
# Lower energies on the original physical cell

The k.N-th order inverse-spacing correction is used only to enter
the induction. All shorter energies use the ordinary current and
the same companion current, on exactly the same pressure graph.
-/
set_option autoImplicit false
set_option maxRecDepth 6900
set_option maxHeartbeats 3800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set MeasureTheory
open PressureEnergy (Box Flux event)
open Recovery.Product (power positive_mem)
open Higher (plainRaw plainDensity word_bound)
open scoped ContDiff

variable {k : Cut} {n : ℕ} {x : Point} {w v M L ε s c : ℝ} {b : Box} {m : ℝ → ℝ}

theorem word_step (hn : 0 < n) : Hierarchy.positive n = Hierarchy.lower (n+1) := by
  ext α
  constructor
  · intro h
    have hl : 0 < α.length := by
      rcases Finset.mem_union.mp h with a|a
      · exact List.length_pos_iff.mpr (Finset.mem_erase.mp a).1
      rw [StripNorm.mem_topWords.mp a]
      exact hn
    exact Finset.mem_erase.mpr ⟨List.ne_nil_of_length_pos hl,StripNorm.mem_lowWords.mpr
      (Nat.lt_succ_of_le (word_bound h))⟩
  · intro h
    exact positive_mem (List.length_pos_iff.mpr (Finset.mem_erase.mp h).1)
      (Nat.le_of_lt_succ (Hierarchy.below h))

theorem lower_mem (h : n+1 ≤ k.N) {α : Word} (a : α ∈ Hierarchy.lower (n+1)) :
    α ∈ Hierarchy.lower k.N :=
  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp a).1, StripNorm.mem_lowWords.mpr
    ((Hierarchy.below a).trans_le h)⟩

def lowerDensity (k : Cut) (n : ℕ) (w : ℝ) (x : Point) :=
  (∑ α ∈ Hierarchy.lower (n+1), w^(2*power α) * k.lowFlux α .t x) +
  (∑ α ∈ Hierarchy.lower (n+1), w^(2*power α) * k.auxFlux α .t x)

def lowerEnergy (k : Cut) (b : Box) (n : ℕ) (m : ℝ → ℝ) (s : ℝ) :=
  part b (Hierarchy.lower (n+1)) k.lowFlux m s + part b (Hierarchy.lower (n+1)) k.auxFlux m s

def lowerBulk (k : Cut) (n : ℕ) (w v : ℝ) (x : Point) :=
  signed (Hierarchy.lower (n+1)) k.lowFlux w v x + signed (Hierarchy.lower (n+1)) k.auxFlux w v x

def lowerFaces (k : Cut) (b : Box) (n : ℕ) (w s : ℝ) :=
  face b (Hierarchy.lower (n+1)) k.lowFlux w s + face b (Hierarchy.lower (n+1)) k.auxFlux w s

namespace AtPoint
variable (h : k.AtPoint ε M L x)
include h

theorem lowerDensity_nonneg (n : ℕ) (hw : 0 ≤ w) : 0 ≤ k.lowerDensity n w x :=
  add_nonneg
    (Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hw _) (h.lower_nonneg α))
    (Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hw _) (h.companion_nonneg α))

theorem lower_compare (hn : 0 < n) (hN : n+1 ≤ k.N) (hw : 0 ≤ w) :
    plainDensity k.q k.F ε n w x ≤ cost M L * k.lowerDensity n w x := by
  unfold plainDensity lowerDensity
  rw [word_step hn,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α ha
  have hl := lower_mem hN ha
  have e : plainRaw k.q k.F ε n α x = Recovery.Product.pulledScaledRaw k.q k.F ε k.N α x := by
    unfold plainRaw Recovery.Product.pulledScaledRaw StripNorm.density
    rw [if_neg (Hierarchy.below ha).ne,if_neg (Hierarchy.below hl).ne]
  rw [e,← mul_add,mul_left_comm (cost M L)]
  exact mul_le_mul_of_nonneg_left (h.lower α hl) (Real.rpow_nonneg hw _)

theorem signed_le (n : ℕ) (hw : 0 < w) (hv : v ≤ 0) :
    k.lowerBulk n w v x ≤ work (Hierarchy.lower (n+1)) k.lowFlux w x +
      work (Hierarchy.lower (n+1)) k.auxFlux w x := by
  have half (F : Word → Flux) (pos : ∀ α : Word, 0 ≤ F α .t x) :
      signed (Hierarchy.lower (n+1)) F w v x ≤ work (Hierarchy.lower (n+1)) F w x := by
    have fall := signed_add (Hierarchy.lower (n+1)) F hw (neg_nonneg.mpr hv)
      (fun α _ => pos α)
    exact (le_add_of_nonneg_right
      (damping_nonneg _ _ hw.le le_rfl (fun α _ => pos α))).trans fall
  exact add_le_add (half _ h.lower_nonneg) (half _ h.companion_nonneg)

end AtPoint
namespace Regular
variable (h : k.Regular b)
include h

theorem lower_subset (hN : n+1 ≤ k.N) :
    (∀ α ∈ Hierarchy.lower (n+1), b.RegularFlux (k.lowFlux α)) ∧
    (∀ α ∈ Hierarchy.lower (n+1), b.RegularFlux (k.auxFlux α)) :=
  ⟨fun α ha => h.low α (lower_mem hN ha),
    fun α ha => h.aux α (Finset.mem_union_left _ (lower_mem hN ha))⟩

theorem lower_joint (hN : n+1 ≤ k.N) (w : ℝ) :
    b.Joint (k.lowerDensity n w) := by
  obtain ⟨hl,ha⟩ := h.lower_subset hN
  exact (sum_joint fun α hα => ((hl α hα).joint .t).const_mul (w^(2*power α))).add
    (sum_joint fun α hα => ((ha α hα).joint .t).const_mul (w^(2*power α)))

theorem lower_mass (hN : n+1 ≤ k.N) (m : ℝ → ℝ) (hs : s ∈ Icc b.start b.stop) :
    b.mass (k.lowerDensity n (m s)) s = k.lowerEnergy b n m s := by
  obtain ⟨hl,ha⟩ := h.lower_subset hN
  have j {F : Word → Flux} (reg : ∀ α ∈ Hierarchy.lower (n+1), b.RegularFlux (F α)) :
      b.Joint (fun y => ∑ α ∈ Hierarchy.lower (n+1), (m s)^(2*power α) * F α .t y) :=
    sum_joint fun α hx => ((reg α hx).joint .t).const_mul _
  unfold lowerEnergy
  exact ((j hl).mass_add (j ha) hs).trans (congrArg₂ (· + ·) (part_eq hl m hs) (part_eq ha m hs))

theorem lower_cont (hN : n+1 ≤ k.N) (clock : Time.Clock m b.start b.stop c) :
    ContinuousOn (k.lowerEnergy b n m) (Icc b.start b.stop) := by
  obtain ⟨hl,ha⟩ := h.lower_subset hN
  exact (part_cont hl clock.cont clock.pos).add (part_cont ha clock.cont clock.pos)

theorem lower_rate (hN : n+1 ≤ k.N) (hs : s ∈ Ico b.start b.stop) (hm : 0 < m s)
    (hd : HasDerivWithinAt m v (Ici s) s) :
    HasDerivWithinAt (k.lowerEnergy b n m)
      (b.mass (k.lowerBulk n (m s) v) s + k.lowerFaces b n (m s) s) (Ici s) s := by
  obtain ⟨hl,ha⟩ := h.lower_subset hN
  have low := signed_joint hl (m s) v
  have aux := signed_joint ha (m s) v
  have hr := (part_rate hl hs hm hd).add (part_rate ha hs hm hd)
  unfold lowerBulk lowerFaces
  rw [low.mass_add aux (Ico_subset_Icc_self hs),add_add_add_comm]
  exact hr

end Regular
#print axioms AtPoint.lower_compare
#print axioms AtPoint.signed_le
#print axioms Regular.lower_mass
#print axioms Regular.lower_rate
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
