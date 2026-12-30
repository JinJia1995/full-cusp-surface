import MHDFourCusp.PressureLeibniz
import MHDFourCusp.PressureChart

/-! The chart variables and their smoothness do not require the
integrated pressure operator or multiplier estimates. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (Chart Data)
open scoped ContDiff

abbrev Q := Cusp.Frame.Q (Fin 2) State

def normalIndex : Index := some 0
def sideIndex (i : Fin 2) : Index := some i.succ

def pack (v : Data) : Q := (v.U,(v.J,v.K),v.V,v.W)
def state (q : Chart) (x : Point) : Q := pack (q.data x)

/-- Smoothness at a point is local. In particular, no lower bound for
the spacing on an entire family of strips enters the commutation. -/
structure Smooth (q : Chart) (x : Point) : Prop where
  valid : q.Valid x
  physical : ContDiffAt ℝ ∞ q.u (q.graph x)
  graph : ContDiffAt ℝ ∞ q.Φ x
  speed : ContDiffAt ℝ ∞ q.e.speed (q.args x)
  vector : ContDiffAt ℝ ∞ q.e.vector (q.args x)

namespace Smooth
variable {q : Chart} {x : Point} (h : Smooth q x)
include h

theorem valid_germ : ∀ᶠ y in 𝓝 x, q.Valid y := by
  obtain ⟨c,hc⟩ := h.valid.coordinate
  have ht := h.valid.graph_smooth.continuousAt.tendsto
  have ha := (h.valid.args_D 0).diff.continuousAt.tendsto
  have hs := (h.speed.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hv := (h.vector.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [h.valid.graph.eventually (by simp), h.valid.J_positive,
    ht.eventually (h.valid.solution.eventually (by simp)),
    ht.eventually (eventually_eventually_nhds.mpr h.valid.physical),
    eventually_eventually_nhds.mpr hc, ha.eventually hs, ha.eventually hv,
    ha.eventually (eventually_eventually_nhds.mpr h.valid.eigen.eigen),
    ha.eventually (eventually_eventually_nhds.mpr h.valid.eigen.unit)]
    with y hy hj hu hp he h₁ h₂ h₃ h₄
  exact ⟨hu,hp,hy,hj,⟨c,he⟩,h₁.differentiableAt le_rfl,h₂.differentiableAt le_rfl,h₃,h₄⟩

theorem U : ContDiffAt ℝ ∞ q.U x :=
  h.physical.comp x (contDiffAt_id.add
    ((h.graph.sub PressureRows.label.contDiff.contDiffAt).smul contDiffAt_const))

theorem packed : ContDiffAt ℝ ∞ (state q) x := by
  have hj : ContDiffAt ℝ ∞ q.J x := step_smooth h.graph normalIndex
  have hk : ContDiffAt ℝ ∞ (fun y i => q.K i y) x :=
    contDiffAt_pi.mpr fun i => step_smooth h.graph (sideIndex i)
  have hw : ContDiffAt ℝ ∞ (fun y i => q.W i y) x :=
    contDiffAt_pi.mpr fun i => step_smooth h.U (sideIndex i)
  have ha : ContDiffAt ℝ ∞ q.args x := h.U.prodMk hk
  have hv : ContDiffAt ℝ ∞ q.V x := (hj.inv h.valid.positive.ne').smul
    ((step_smooth h.U normalIndex).sub (h.vector.comp x ha))
  exact h.U.prodMk ((hj.prodMk hk).prodMk (hv.prodMk hw))

end Smooth
end MHDFourCusp.MHD.PressureWord
end
#print axioms MHDFourCusp.MHD.PressureWord.Smooth.valid_germ
#print axioms MHDFourCusp.MHD.PressureWord.Smooth.packed
