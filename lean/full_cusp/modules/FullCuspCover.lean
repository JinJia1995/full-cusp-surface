import FullCuspModel
import FullCuspLeaves

/-!
# Covering a centered period cell

The last slice of a tilted clock is a graph in physical time. Its first
contact is already known. The comparison argument of FullCuspModel
puts all such contacts in one sine chart. The curvature estimate of
FullCuspLeaves then supplies the quantitative separation required by
the maximization argument.
-/
namespace Cusp.FullCover
open Cusp.FullLeaves

variable {κ lo hi t₀ a b μ η : ℝ} {s : Slope → ℝ} {c : Slope → Angles}
  {m : Slope → Angles → ℝ → ℝ}

theorem lastSlices_from_jets
    (hκ : 0 < κ) (sm : κ ≤ 1/12) (hlo : 0 < lo)
    (narrow : hi < lo*(1+κ/20)) (h : Spacing (qCos κ) vSin s c m κ lo hi t₀ a b)
    (hμ : 0 < μ) (small : η < μ*(lo/2)*κ) (jets : WellJets κ η μ s c m) :
    LastSlices (qCos κ) vSin s c κ lo hi := by
  have inside (p : Slope) (hp : ‖p‖ ≤ κ) (i : Fin 2) : 1/5 ≤ Real.cos (c p i) :=
    contact_cos hκ sm hlo narrow h.first h.short hp i
  exact h.lastSlices (well_separation hκ (half_pos hlo) hμ small
    (h.half_lower hκ sm hlo) inside jets)

theorem cover_from_jets
    (hκ : 0 < κ) (sm : κ ≤ 1/12) (hlo : 0 < lo)
    (narrow : hi < lo*(1+κ/20)) (h : Spacing (qCos κ) vSin s c m κ lo hi t₀ a b)
    (hμ : 0 < μ) (small : η < μ*(lo/2)*κ)
    (rep : ∀ p, ‖p‖ ≤ κ → ∀ i, |c p i| ≤ Real.pi)
    (jets : WellJets κ η μ s c m) :
    ∃ p, ‖p‖ < κ ∧ c p = 0 ∧ ∀ r, ‖r‖ ≤ κ → s r ≤ s p :=
  centered_cover hκ sm hlo h.order narrow
    (lastSlices_from_jets hκ sm hlo narrow h hμ small jets) rep

end Cusp.FullCover
#print axioms Cusp.FullCover.cover_from_jets
