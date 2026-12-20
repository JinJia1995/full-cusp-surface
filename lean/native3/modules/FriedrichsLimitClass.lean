import FriedrichsCylinderSection
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace Cusp.LocalConstruction
open MeasureTheory Filter
open scoped Topology ENNReal
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E]

theorem L2_limit_rep_of_pointwise
    (w : ℕ → Lp E 2 μ) (L : Lp E 2 μ) (v : ℕ → X → E) (P : X → E)
    (hL : Tendsto w atTop (𝓝 L))
    (hW : ∀ n, (⇑(w n) : X → E) =ᵐ[μ] v n)
    (hP : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (P x))) :
    (⇑L : X → E) =ᵐ[μ] P := by
  obtain ⟨ns,hns,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  filter_upwards [hae,ae_all_iff.2 hW] with x hx he
  have hh : Tendsto (fun i => v (ns i) x) atTop (𝓝 (P x)) := (hP x).comp hns.tendsto_atTop
  exact tendsto_nhds_unique (hx.congr (fun n => he (ns n))) hh

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.L2_limit_rep_of_pointwise
