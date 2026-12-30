import MHDFourCusp.PeakTen

/-!
# Necessity of the ten orders for compatible offsets
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

open Prescribed (Rank)
open Family (leftFast leftSlow rightSlow rightFast)

variable {d : Family → ℝ} {r : Rank}

theorem Balanced.reverse (h : Balanced d) : Balanced (-d) := by
  simp only [Balanced,Pi.neg_apply,neg_sub_neg,← neg_sub (d rightFast) (d leftFast),
    ← neg_sub (d rightSlow) (d leftSlow),neg_div]
  exact congrArg Neg.neg h

theorem Balanced.nested (h : Balanced d) (pos : d leftFast < d rightFast) :
    d leftSlow < d rightSlow ∧ d rightSlow-d leftSlow < d rightFast-d leftFast := by
  have s := slow_pos critical_mem
  have f := fast_pos critical_mem
  have p := sub_pos.mpr pos
  have e := (div_eq_div_iff f.ne' s.ne').mp h
  have lt := mul_pos p s
  have a : 0 < d rightSlow-d leftSlow :=
    pos_of_mul_pos_left (by rw [← e]; exact lt) f.le
  exact ⟨sub_pos.mp a,lt_of_mul_lt_mul_right (by
    linarith only [e,mul_pos a speed_gap]) s.le⟩

theorem Balanced.five (h : Balanced d) (inj : Function.Injective d)
    (pos : d leftFast < d rightFast) : Five d := by
  obtain ⟨g,a⟩ := h.nested pos
  rcases lt_or_gt_of_ne (inj.ne (by decide : leftSlow ≠ leftFast)) with b|b
  · rcases lt_or_gt_of_ne (inj.ne (by decide : rightSlow ≠ leftFast)) with c|c
    · exact .inl ⟨g,c,pos⟩
    exact .inr (.inl ⟨b,c,by linarith only [a,b]⟩)
  rcases lt_or_gt_of_ne (inj.ne (by decide : rightSlow ≠ rightFast)) with c|c
  · exact .inr (.inr (.inl ⟨b,g,c⟩))
  rcases lt_or_gt_of_ne (inj.ne (by decide : leftSlow ≠ rightFast)) with e|e
  · exact .inr (.inr (.inr (.inl ⟨b,e,c⟩)))
  exact .inr (.inr (.inr (.inr ⟨pos,e,g⟩)))

theorem Balanced.classify (h : Balanced d) (g : Preserves r d) : Ten r := by
  have inj := g.injective r.injective
  have t := g.reflect r.injective
  rcases lt_or_gt_of_ne (inj.ne (by decide : leftFast ≠ rightFast)) with l|l
  · exact .inl ((h.five inj l).transfer t)
  have a : Function.Injective (-d) := fun _ _ e => inj (neg_inj.mp e)
  exact .inr ((h.reverse.five a (neg_lt_neg l)).transfer
    (fun i j lt => t j i (neg_lt_neg_iff.mp lt)))

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Balanced.reverse
#print axioms MHDFourCusp.MHD.General.OnePeak.Balanced.nested
#print axioms MHDFourCusp.MHD.General.OnePeak.Balanced.five
#print axioms MHDFourCusp.MHD.General.OnePeak.Balanced.classify
