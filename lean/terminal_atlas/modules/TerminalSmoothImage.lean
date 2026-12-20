import SmoothResult

namespace Cusp.TerminalUpgrade

open Set Filter
open Cusp.StripNorm Cusp.SimpleWave Cusp.Frame Cusp.Chain Cusp.Normal Cusp.Strip
open scoped Topology ContDiff

/-- A backward space-time neighborhood definition, using the actual time
coordinate of the physical point. -/
def PhysicalGradientSingular {D : Type*} [PseudoMetricSpace D]
    (clock g : D → ℝ) (T : ℝ) (p : D) :=
  ∀ r > 0, ∀ δ > 0, ∀ B : ℝ, ∃ x, dist x p < r ∧ clock x ∈ Ioo (T-δ) T ∧ B < g x

theorem physicalGradientSingular_of_path {D ι : Type*} [PseudoMetricSpace D]
    {L : Filter ι} [L.NeBot] {clock g : D → ℝ} {T : ℝ} {p : D} {Y : ι → D}
    (hp : Tendsto Y L (𝓝 p)) (ht : Tendsto (clock ∘ Y) L (𝓝[<] T))
    (hg : Tendsto (g ∘ Y) L atTop) :
    PhysicalGradientSingular clock g T p := by
  intro r hr δ hδ B
  have near := hp.eventually (Metric.ball_mem_nhds p hr)
  have time := ht.eventually (Ioo_mem_nhdsLT (show T-δ < T by linarith))
  have unbounded := hg.eventually (eventually_gt_atTop B)
  obtain ⟨i,hi,hti,hgi⟩ := (near.and (time.and unbounded)).exists
  exact ⟨Y i, hi, hti, hgi⟩

/-- Unlike the currently exported single contact path, this returns every
zero of the terminal spacing for the same smooth physical solution. -/
theorem smoothResult_zero_image_singular
    {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
    {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
    {S : Q ι E → Cusp.LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
    {A : E → E →L[ℝ] E} {K : Set (Q ι E)}
    {n N : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
    {ref : Reference b f w x₀ K} {ax : Axes e t a y θ l lo up ref.r}
    {win : ShapeWindow ref} {field : D → E} {τ T ξ ρ : ℝ}
    (res : SmoothResult ax win S A N field τ T ξ ρ)
    (ht : Cusp.Plane.T w x₀ - τ < T) :
    ∃ G P : Icc lo up → ℝ, Continuous G ∧ Continuous P ∧
      (∃ z, G z = 0) ∧ ∀ z, G z = 0 →
        PhysicalGradientSingular θ (fun x => ‖directional e a field x‖) T (ax.labelLine T z (P z)) := by
  obtain ⟨_,_,_,h,g,J,_,_,_,_,_,late,_,G,P,hG,_,_,hP,_,_,_,_,along,_,_,z₀,hz₀,_,_,_⟩ := res
  refine ⟨G,P,hG,hP,⟨z₀,hz₀⟩,?_⟩
  intro z hz
  let t₀ := Cusp.Plane.T w x₀ - τ
  let Tmax := Cusp.Plane.T w x₀ + τ
  let I := Ico t₀ (min T Tmax)
  have hI : Nonempty I := ⟨⟨t₀,le_rfl,lt_min ht (ht.trans late)⟩⟩
  letI : Nonempty I := hI
  let Y : I → D := fun v => Cusp.FromGraph.graphMap e a l (g v).φ (ax.point v z)
  obtain ⟨B,_,fact⟩ := along.2
  have hy := (fact z).1
  have hg := (fact z).2.2.2.mpr hz
  have clock : (fun v : I => θ (Y v)) = fun (v : I) => (v : ℝ) := by
    funext v
    exact (ax.labelLine_coord v z ((g v).φ (ax.point v z))).1
  apply physicalGradientSingular_of_path (L := (atTop : Filter I)) (Y := Y) hy
  · rw [Function.comp_def, clock]
    exact contact_approach ht late
  · exact hg

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.smoothResult_zero_image_singular
