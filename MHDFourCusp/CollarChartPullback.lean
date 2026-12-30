import MHDFourCusp.PressureChart
import MHDFourCusp.PressureLeibniz

/-! Return from physical Cartesian jets to pressure-coordinate jets.
Only the scalar normal derivative of the pressure label is inverted.
No high-order jet of the inverse coordinate map is needed. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows.Chart
open Cusp Set Filter Topology
open Divergence (Point)
open scoped ContDiff Topology
variable {g : Chart} {z : Point}

def normalLabel (g : Chart) (p : Point) : ℝ := g.e.ℓ (D db g.u p)
def graphSlope (g : Chart) (a p : Point) : ℝ :=
  (label a - g.e.ℓ (D a g.u p)) / g.normalLabel p

theorem normalLabel_inv (h : g.Valid z) :
    g.normalLabel (g.graph z) = (g.J z)⁻¹ := by
  have hb := (h.gauge db).self_of_nhds
  rw [label_b,U_D (h.graph.differentiableAt (by decide))
    (h.solution.differentiableAt (by decide)),label_b,sub_smul,one_smul,← add_sub_assoc,add_sub_cancel_left,
    map_smul,smul_eq_mul] at hb
  change g.J z * g.normalLabel (g.graph z) = 1 at hb
  calc
    g.normalLabel (g.graph z) = (g.J z)⁻¹ * (g.J z * g.normalLabel (g.graph z)) := by
      rw [← mul_assoc,inv_mul_cancel₀ h.positive.ne',one_mul]
    _ = (g.J z)⁻¹ := by rw [hb,mul_one]

theorem graphSlope_eq (h : g.Valid z) (a : Point) :
    g.graphSlope a (g.graph z) = D a g.Φ z-label a := by
  have hh := (h.gauge a).self_of_nhds
  rw [U_D (h.graph.differentiableAt (by decide)) (h.solution.differentiableAt (by decide)),
    map_add,map_smul,smul_eq_mul] at hh
  have hne : g.normalLabel (g.graph z) ≠ 0 := by
    rw [normalLabel_inv h]
    exact inv_ne_zero h.positive.ne'
  apply (div_eq_iff hne).mpr
  unfold normalLabel
  linarith only [hh]

theorem derivative_pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : g.Valid z) {f : Point → E} (hf : DifferentiableAt ℝ f (g.graph z)) (a : Point) :
    D a (f ∘ g.graph) z =
      (fun p => D a f p + g.graphSlope a p • D db f p) (g.graph z) := by
  change D a (fun x => f (g.graph x)) z = _
  rw [((HasD.eval hf _).comp (graph_D (h.graph.differentiableAt (by decide)) a)).value]
  change D (a + (D a g.Φ z - label a) • db) f (g.graph z) =
    D a f (g.graph z) + g.graphSlope a (g.graph z) • D db f (g.graph z)
  rw [graphSlope_eq h a]
  simp only [D,map_add,map_smul]

theorem data_pullback (h : g.Valid z) :
    g.data z =
      ⟨g.u (g.graph z), (g.normalLabel (g.graph z))⁻¹,
        fun i => g.graphSlope (dy i) (g.graph z),
        D db g.u (g.graph z) -
          g.normalLabel (g.graph z) •
            g.e.vector (g.u (g.graph z),fun i => g.graphSlope (dy i) (g.graph z)),
        fun i => D (dy i) g.u (g.graph z) + g.graphSlope (dy i) (g.graph z) •
          D db g.u (g.graph z)⟩ := by
  have hk (i : Axis) : g.graphSlope (dy i) (g.graph z) = g.K i z := by
    rw [graphSlope_eq h,label_y,sub_zero]
    rfl
  have hK : (fun i => g.graphSlope (dy i) (g.graph z)) = fun i => g.K i z := funext hk
  rw [hK,normalLabel_inv h,inv_inv]
  have hV : g.V z = D db g.u (g.graph z) - (g.J z)⁻¹ • g.e.vector (g.args z) := by
    rw [V,U_D (h.graph.differentiableAt (by decide)) (h.solution.differentiableAt (by decide)),
      label_b,sub_smul,one_smul,← add_sub_assoc,add_sub_cancel_left,smul_sub]
    change (g.J z)⁻¹ • g.J z • _ - _ = _
    rw [inv_smul_smul₀ h.positive.ne']
  have hW (i : Axis) : g.W i z = D (dy i) g.u (g.graph z) + g.K i z • D db g.u (g.graph z) := by
    rw [W,U_D (h.graph.differentiableAt (by decide)) (h.solution.differentiableAt (by decide)),
      label_y,sub_zero]
    rfl
  unfold data
  rw [hV,show (fun i => g.W i z) = _ from funext hW]
  simp only [hk]
  rfl

/-! The same physical first-order operator is applied again for each
coordinate derivative. This is an identity of ordered words, not
a bound on derivatives of the inverse chart. -/
open PressureWord (Word Index jet step)
def pullStep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Chart) (i : Index) (f : Point → E) : Point → E := fun p =>
  D (Cartesian.e i) f p +
    g.graphSlope (Cartesian.e i) p • D db f p

def pullWord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Chart) (α : Word) (f : Point → E) : Point → E :=
  match α with
  | [] => f
  | i::β => pullWord g β (pullStep g i f)

theorem graphSlope_smooth (h : g.Valid z)
    (hu : ContDiffAt ℝ ∞ g.u (g.graph z)) (a : Point) :
    ContDiffAt ℝ ∞ (g.graphSlope a) (g.graph z) := by
  have hd (b : Point) : ContDiffAt ℝ ∞ (D b g.u) (g.graph z) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hg (b : Point) : ContDiffAt ℝ ∞ (fun p => g.e.ℓ (D b g.u p)) (g.graph z) :=
    g.e.ℓ.contDiff.contDiffAt.comp _ (hd b)
  exact (contDiffAt_const.sub (hg a)).div (hg db) (by
    change g.normalLabel (g.graph z) ≠ 0
    rw [normalLabel_inv h]
    exact inv_ne_zero h.positive.ne')

theorem pullWord_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ᶠ w in 𝓝 z, g.Valid w) (hu : ContDiffAt ℝ ∞ g.u (g.graph z))
    {f : Point → E} (hf : ContDiffAt ℝ ∞ f (g.graph z)) (α : Word) :
    PressureWord.jet α (f ∘ g.graph) z = pullWord g α f (g.graph z) := by
  induction α generalizing f with
  | nil => rfl
  | cons i β ih =>
    have hk : step i (f ∘ g.graph) =ᶠ[𝓝 z] pullStep g i f ∘ g.graph := by
      filter_upwards [h,h.self_of_nhds.graph_smooth.continuousAt.tendsto.eventually
        ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))] with w hw hfw
      exact derivative_pullback hw (hfw.differentiableAt le_rfl) _
    have hd (b : Point) : ContDiffAt ℝ ∞ (D b f) (g.graph z) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hS : ContDiffAt ℝ ∞ (pullStep g i f) (g.graph z) :=
      (hd _).add ((graphSlope_smooth h.self_of_nhds hu _).smul (hd _))
    rw [PressureWord.jet_cons,(PressureWord.jet_congr hk β).self_of_nhds,ih hS]
    rfl

end MHDFourCusp.MHD.PressureRows.Chart
end
#print axioms MHDFourCusp.MHD.PressureRows.Chart.derivative_pullback
#print axioms MHDFourCusp.MHD.PressureRows.Chart.data_pullback

#print axioms MHDFourCusp.MHD.PressureRows.Chart.pullWord_eq
