import MHDFourCusp.CollarChartPullback

/-! Recover a Cartesian word by differentiating in a regular pressure
chart. Each factor comes from the triangular graph differential;
neither an inverse chart nor its higher derivatives are introduced. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows.Chart
open Cusp Filter Topology
open Divergence (Point)
open PressureWord (Word Index jet step)
open scoped ContDiff Topology
variable {g : Chart} {z : Point}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cartesianStep (g : Chart) (i : Index) (f : Point → E) : Point → E :=
  fun w => D (Cartesian.e i) f w -
    ((D (Cartesian.e i) g.Φ w - label (Cartesian.e i)) / g.J w) • D db f w

theorem derivative_cartesian (h : g.Valid z) {f : Point → E}
    (hf : DifferentiableAt ℝ f (g.graph z)) (a : Point) :
    D a f (g.graph z) = D a (f ∘ g.graph) z -
      ((D a g.Φ z - label a) / g.J z) • D db (f ∘ g.graph) z := by
  have hb := derivative_pullback h hf db
  have ha := derivative_pullback h hf a
  dsimp only [] at hb ha
  rw [graphSlope_eq h db,label_b] at hb
  rw [graphSlope_eq h a] at ha
  have hJ : D db (f ∘ g.graph) z = g.J z • D db f (g.graph z) := by
    change D db (f ∘ g.graph) z =
      D db g.Φ z • D db f (g.graph z)
    calc
      D db (f ∘ g.graph) z =
          (1:ℝ) • D db f (g.graph z) + (D db g.Φ z-1) • D db f (g.graph z) := by
        simpa only [one_smul] using hb
      _ = D db g.Φ z • D db f (g.graph z) := by rw [← add_smul]; congr 1; ring
  rw [ha,hJ,smul_smul,div_mul_cancel₀ _ h.positive.ne',add_sub_cancel_right]

def cartesianWord (g : Chart) (α : Word) (f : Point → E) : Point → E :=
  match α with
  | [] => f
  | i::β => cartesianWord g β (cartesianStep g i f)

theorem cartesianWord_congr {f F : Point → E} (he : f =ᶠ[𝓝 z] F) (α : Word) :
    cartesianWord g α f =ᶠ[𝓝 z] cartesianWord g α F := by
  induction α generalizing f F with
  | nil => exact he
  | cons i α ih =>
    apply ih
    filter_upwards [he.fderiv (𝕜 := ℝ)] with w h
    simp only [cartesianStep,D,h]

theorem cartesianWord_eq (h : ∀ᶠ w in 𝓝 z, g.Valid w)
    {f : Point → E} (hf : ContDiffAt ℝ ∞ f (g.graph z)) (α : Word) :
    PressureWord.jet α f (g.graph z) = cartesianWord g α (f ∘ g.graph) z := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    have hk : step i f ∘ g.graph =ᶠ[𝓝 z] cartesianStep g i (f ∘ g.graph) := by
      filter_upwards [h,h.self_of_nhds.graph_smooth.continuousAt.tendsto.eventually
        ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))] with w hw hfw
      exact derivative_cartesian hw (hfw.differentiableAt le_rfl) _
    rw [PressureWord.jet_cons,ih (PressureWord.step_smooth hf i)]
    exact (cartesianWord_congr hk α).self_of_nhds

end MHDFourCusp.MHD.PressureRows.Chart
end

#print axioms MHDFourCusp.MHD.PressureRows.Chart.cartesianWord_eq
