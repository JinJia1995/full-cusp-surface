import MHDFourCusp.TiltedMovingSoftTruncate
import MHDFourCusp.TiltedMovingSoftSigned
import MHDFourCusp.TiltedMovingSoftEnergy

/-!
# Restricting a physical cut to fewer words

The normal multiplier, the profile, the true minimum, the lapse
and the clock are unchanged. Only the two composition bounds have
to be evaluated at the new order.
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open LowerMaterial
open Recovery.Product
open PressureEnergy (Fields)

def restrictOrder (k : Cut) (n : ℕ) : Cut := {k with N := n}

def changeCosts (b : RowBounds) (F O : ℝ) : RowBounds := {b with force := F, op := O}

variable {k : Cut} {x : Point} {b : RowBounds} {n : ℕ}
variable {m ε M L c P A B K C H R D Γ F O : ℝ}

theorem restrict_input (hn : n ≤ k.N) (P M L : ℝ) :
    (k.restrictOrder n).inputCost P M L ≤ k.inputCost P M L := by
  have sub : Hierarchy.lower n ⊆ Hierarchy.lower k.N :=
    fun _ a => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp a).1,
      StripNorm.mem_lowWords.mpr ((Hierarchy.below a).trans_le hn)⟩
  have size : ((Hierarchy.lower n).card : ℝ) ≤ (Hierarchy.lower k.N).card :=
    Nat.cast_le.mpr (Finset.card_le_card sub)
  unfold inputCost Fields.endpointCost
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl size) (by positivity)

theorem Core.restrictOrder (h : k.Core x m ε M L c P A B K C) (hn : n ≤ k.N) :
    (k.restrictOrder n).Core x m ε M L c P A B K C := by
  refine ⟨h.transport,h.test,h.positive,h.falls,h.speed,h.axes,h.tilt,h.kernel,?_⟩
  obtain ⟨G₀,L₀,H₀,Λ,v,Δ,plan,hν,hcut,hx⟩ := h.parameters
  obtain ⟨_,_,_,test,_⟩ := h.test
  have hM := zero_le_one.trans test.major
  have ha : 0 ≤ A := (norm_nonneg (k.G.fields.A (k.F x))).trans h.transport.metric
  have hr : 0 ≤ metricCost M L := by unfold metricCost; positivity
  refine ⟨G₀,L₀,H₀,Λ,v,Δ,
    ⟨plan.compression,plan.strength,plan.width,?_,plan.small,plan.tiny⟩,hν,hcut,hx⟩
  exact (max_le_max (max_le_max (max_le_max le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (restrict_input hn P M L) (by positivity)) hr)) le_rfl)
    le_rfl).trans plan.central

theorem restricted_germs (h : k.Germs x) (n : ℕ) : (k.restrictOrder n).Germs x :=
  ⟨h.smooth,h.lapse,h.image,h.time,h.normal⟩

theorem restricted_background (h : k.BackgroundData x ε c M L A P H R D) (n : ℕ) :
    (k.restrictOrder n).BackgroundData x ε c M L A P H R D :=
  ⟨h.separate,h.metric,h.correction,h.height⟩

theorem restricted_clock (pos : 0 < n) (hn : n ≤ k.N) (hΓ : normalClockSize k.t k.g k.N x ≤ Γ) :
    normalClockSize k.t k.g n x ≤ Γ := by
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)) hΓ
  intro β hβ
  have len : 0 < β.length := by
    rcases Finset.mem_union.mp hβ with h|h
    · exact List.length_pos_iff.mpr (Finset.mem_erase.mp h).1
    rw [StripNorm.mem_topWords.mp h]
    exact by omega
  exact positive_mem len ((Higher.word_bound hβ).trans hn)

theorem restricted_row (h : (k.row b x m ε M L P A).Regular) (hn : n ≤ k.N)
    (cost : RowComposition b.e (n-1) b.region b.low F O) :
    ((k.restrictOrder n).row (changeCosts b F O) x m ε M L P A).Regular :=
  NativeData.shorter_regular h hn cost

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.restrictOrder
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.restricted_clock
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.restricted_row
