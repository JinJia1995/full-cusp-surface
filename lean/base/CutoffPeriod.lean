import ConeStrip

/-!
# Transverse periods of the modified data

Each pair of transverse faces of the new cell gives a pair in the
original cell because the transverse widths agree. The displacement
between the faces is independent of time, since the two origins cancel.
The periods of the old field at the handoff therefore apply throughout
the second slab.
-/
namespace Cusp.Reg
open Set Strip StripNorm

variable {D : Type*} {κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {M τ : ℝ} {χ : D → ℝ} {j : Fin (n+1)}
  {pre aux : Region e t o L E K N M} {first : MovingRegion pre j}

theorem Handoff.modified_period (join : Handoff pre aux first τ χ) (p : E)
    (U V : D → E) (sol : Live pre j U V)
    (same : ∀ i, i ≠ j → pre.up i - pre.lo i = aux.up i - aux.lo i)
    (cut : Cone.Transverse aux.lo aux.up o L j aux.start aux.stop χ χ) :
    Cone.Transverse aux.lo aux.up o L j aux.start aux.stop (modify χ p U) (modify χ p U) := by
  have ht : τ ∈ Icc pre.start pre.stop := ⟨pre.times.trans_eq join.stop,join.stop.ge⟩
  obtain ⟨left,right⟩ := first.d.outer ht.1
  have sub : Icc aux.lo aux.up ⊆ Icc pre.lo pre.up :=
    Icc_subset_Icc (left.trans join.left) (join.right.trans right)
  let embed : Icc aux.lo aux.up → Icc pre.lo pre.up := fun z => ⟨z.val,sub z.property⟩
  intro s hs i hi z w pair
  have oldPair : cellPair pre.lo pre.up i (embed z) (embed w) := by
    unfold cellPair
    rw [same i hi]
    exact pair
  have old := (sol.sides τ ht i hi _ _ oldPair).1
  let d := liftCell aux.lo aux.up o L s w - liftCell aux.lo aux.up o L s z
  have period : Function.Periodic U d := by
    simpa only [d,liftCell,add_sub_add_left_eq_sub] using old
  have cutoff : Function.Periodic χ d := (cut s hs i hi z w pair).1
  have modified : Function.Periodic (modify χ p U) d := by
    intro x
    rw [modify,modify,period x,cutoff x]
  exact ⟨modified,modified⟩

end Cusp.Reg
