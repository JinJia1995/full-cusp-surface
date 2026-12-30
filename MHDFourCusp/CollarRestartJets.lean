import MHDFourCusp.CollarRoofCompare
import MHDFourCusp.CollarExteriorLocal

/-! A normalized Cartesian exterior estimate for the original greatest
development. The artificial cutoff datum is used only for the local
solve; comparison keeps the true datum. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.CollarRoof
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary Set Filter Topology
open MHD MHD.CartesianEnergy Terminal.EntranceCell LocalConstruction Strip
open scoped ContDiff Topology
variable {ε : ℝ} {ξ : PressureEnergy.Space → State}
local notation "P" => perturbedProblem ε ξ
local notation "p₂" => (2 * Real.pi)
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem exterior_smooth_jets_on_greatest {K A r η : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hr : 0 < r) (hη : 0 < η) (hΩ : Metric.ball rest η ⊆ MHD.Ω)
    (m : ℕ) :
    ∃ a > (0:ℝ), a = η/(2*(K+1)) ∧ ∃ ρ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {ε : ℝ}
      {ξ : PressureEnergy.Space → State}, ε ∈ Ioc 0 a →
      ∀ {R : ℝ → ℝ}, (∀ x, 0 < R x) → (∀ x y, R x-R y ≤ |x-y|/2) →
      ∀ {s c H : ℝ}, 0 < s → H < ρ → (∀ x, |x-c| ≤ r → s < R x) →
      ∀ (u : Development (perturbedProblem ε ξ)), Greatest u →
        Cauchy.under (longRoof R) ⊆ u.dom →
      ∀ {B : ℝ}, η ≤ B → Ball B →
        MapsTo u.sol (Cauchy.under (longRoof R)) (Metric.closedBall rest B) →
        SpeedBound (perturbedProblem ε ξ) MHD.metric (Metric.closedBall rest B) (7/4) →
      let f := normalizedSlice s c ε u.sol
      (∀ z : Point 2, |z 0| ≤ 2*r → ContDiffAt ℝ ∞ f z) →
      (∀ z : Point 2, |z 0| ≤ 2*r → ∀ β : List (Fin 3), β.length ≤ m+6 →
        ‖Chain.mixed ax β f z‖ ≤ A) →
      (∀ z : Point 2, |z 0| ≤ 2*r → f (z+p₂ • ax 1) = f z) →
      (∀ z : Point 2, |z 0| ≤ 2*r → f (z+p₂ • ax 2) = f z) →
      (∀ z : Point 2, |z 0| ≤ 2*r → ‖FullShear.Aug.physical (f z)‖ ≤ K) →
      ∀ p ∈ patchZone s c r H, p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧
        (∀ α : MHD.PressureWord.Word, α.length ≤ m →
          ‖MHD.PressureWord.jet α (scaledField ε u.sol) p‖ ≤ C) := by
  obtain ⟨a,ha,haEq,ρ,hρ,C,hC,hSolve⟩ := exterior_local_from_germs hK hA hr hη hΩ m
  refine ⟨a,ha,haEq,ρ,hρ,C,hC,?_⟩
  intro ε ξ hε R hR hSlope s c H hs hH hslab u hu hold B hB ball oldBall hSpeed f hsm hj hp hq hb
  obtain ⟨v,hv,hper,htrace,hpde⟩ := hSolve u.sol ε s c hε hsm hj hp hq hb
  have inrect (p : Space 2) (ht : time 2 p ∈ Ico s (s+H)) (hx : |longitudinal 2 p-c| < r) :
      p ∈ CollarScaled.rectangle s c ρ r := by
    refine ⟨?_,hx⟩
    change |time 2 p-s| < ρ
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2,hH]
  have hPDE (p : Space 2) (ht : time 2 p ∈ Ico s (s+H)) (hx : |longitudinal 2 p-c| < r) :
      v p ∈ Metric.closedBall rest B ∧ ContDiffAt ℝ 1 v p ∧ equation
        (perturbedProblem ε ξ).A (perturbedProblem ε ξ).D v p := by
    obtain ⟨hvB,hEq,_⟩ := hpde p (inrect p ht hx)
    refine ⟨Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hvB).le.trans hB),
      hv.contDiffAt.of_le (by simp),?_⟩
    have h := hEq.2
    rw [MHD.residual_split] at h
    exact h
  have eq := greatest_germ_of_exterior hR hSlope hs hr hslab u hu v hold ball oldBall hSpeed hPDE
    (fun j p _ => hper j p) htrace
  intro p hp
  have hz := zone_in_rectangle hp
  obtain ⟨hin,he⟩ := eq p hp
  exact ⟨hin,hv.contDiffAt.congr_of_eventuallyEq he,fun α hα => by
    have hh : scaledField ε u.sol =ᶠ[𝓝 p] scaledField ε v :=
      he.mono fun z hz => by simp only [scaledField,hz]
    rw [(MHD.PressureWord.jet_congr hh α).self_of_nhds]
    exact (hpde p (inrect p hz.1 hz.2)).2.2 α hα⟩

theorem exterior_jets_on_greatest {K A r η : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hr : 0 < r) (hη : 0 < η) (hΩ : Metric.ball rest η ⊆ MHD.Ω)
    (m : ℕ) :
    ∃ a > (0:ℝ), ∃ ρ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {ε : ℝ}
      {ξ : PressureEnergy.Space → State}, ε ∈ Ioc 0 a →
      ∀ {R : ℝ → ℝ}, (∀ x, 0 < R x) → (∀ x y, R x-R y ≤ |x-y|/2) →
      ∀ {s c H : ℝ}, 0 < s → H < ρ → (∀ x, |x-c| ≤ r → s < R x) →
      ∀ (u : Development (perturbedProblem ε ξ)), Greatest u →
        Cauchy.under (longRoof R) ⊆ u.dom →
      ∀ {B : ℝ}, η ≤ B → Ball B →
        MapsTo u.sol (Cauchy.under (longRoof R)) (Metric.closedBall rest B) →
        SpeedBound (perturbedProblem ε ξ) MHD.metric (Metric.closedBall rest B) (7/4) →
      let f := normalizedSlice s c ε u.sol
      (∀ z : Point 2, |z 0| ≤ 2*r → ContDiffAt ℝ ∞ f z) →
      (∀ z : Point 2, |z 0| ≤ 2*r → ∀ β : List (Fin 3), β.length ≤ m+6 →
        ‖Chain.mixed ax β f z‖ ≤ A) →
      (∀ z : Point 2, |z 0| ≤ 2*r → f (z+p₂ • ax 1) = f z) →
      (∀ z : Point 2, |z 0| ≤ 2*r → f (z+p₂ • ax 2) = f z) →
      (∀ z : Point 2, |z 0| ≤ 2*r → ‖FullShear.Aug.physical (f z)‖ ≤ K) →
      ∀ p ∈ patchZone s c r H, p ∈ u.dom ∧
        (∀ α : MHD.PressureWord.Word, α.length ≤ m →
          ‖MHD.PressureWord.jet α (scaledField ε u.sol) p‖ ≤ C) := by
  obtain ⟨a,ha,_,ρ,hρ,C,hC,solve⟩ := exterior_smooth_jets_on_greatest hK hA hr hη hΩ m
  refine ⟨a,ha,ρ,hρ,C,hC,?_⟩
  intro ε ξ he R hR hSlope s c H hs hH hslab u hu hold B hB ball hOld hSpeed f
    hsm hj hp hq hb p hz
  obtain ⟨hin,_,hjets⟩ := solve he hR hSlope hs hH hslab u hu hold hB ball hOld
    hSpeed hsm hj hp hq hb p hz
  exact ⟨hin,hjets⟩

end MHDFourCusp.CollarRoof
end
#print axioms MHDFourCusp.CollarRoof.exterior_jets_on_greatest

#print axioms MHDFourCusp.CollarRoof.exterior_smooth_jets_on_greatest
