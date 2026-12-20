import CellStrong

/-!
# Time continuity of a spatial derivative on a fixed cell

Fix the time s. The squared L² distance from the derivative at time s
is the integral of a continuous function of time and space over a compact
cell. This integral is continuous and vanishes at s.
-/
namespace Cusp.Reg
open Filter Set Chain Strip MeasureTheory
open scoped ContDiff Topology

variable {D : Type*} {κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem smoothJet_continuous (e : κ → D) (lo up : Point n) (o : ℝ → D)
    (L : Point n →L[ℝ] D) (ho : Continuous o)
    (f : D → E) (hf : ContDiff ℝ ∞ f) (α : List κ) :
    Continuous (fun t => smoothJet e lo up o L t f hf α) := by
  let F := fun t z => mixed e α f (liftCell lo up o L t z)
  let J := fun t => smoothJet e lo up o L t f hf α
  have chart : Continuous (Function.uncurry (liftCell lo up o L)) :=
    (ho.comp continuous_fst).add (L.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have joint : Continuous (fun p : ℝ × Icc lo up => F p.1 p.2) :=
    (Composition.smooth e α hf).continuous.comp chart
  apply continuous_iff_continuousAt.mpr
  intro s
  have fixed : Continuous (F s) := cell_jet_continuous e lo up o L s f hf α
  have identity (t : ℝ) : ‖J t - J s‖^2 =
      ∫ z, ‖F t z - F s z‖^2 ∂Cell.cellVolume lo up := by
    unfold J smoothJet
    rw [← MemLp.toLp_sub,cell_norm_sq]
    rfl
  have square : Continuous (fun t => ‖J t - J s‖^2) := by
    simp_rw [identity]
    exact Spatial.continuous_integral (Cell.cellVolume lo up)
      (f := fun t z => ‖F t z - F s z‖^2) ((joint.sub (fixed.comp continuous_snd)).norm.pow 2)
  have dist : Continuous (fun t => ‖J t - J s‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using square.sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_self,norm_zero] using dist.tendsto s

end Cusp.Reg
