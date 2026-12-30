import MHDFourCusp.TiltedRestart27Four
import MHDFourCusp.TiltedMovingSupport

/-!
# The actual contact pencils retain their centers and the old subcell

All four outputs below are obtained at once for the same perturbed
development. Their periodic tilted charts and the labels where the
clock attains contact are retained for moving-center arguments.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart Axis dy)
open Linearized (timingData)

theorem graphs_after_tilt_supported (L B J A : Family → ℝ)
    (hL : ∀ i, 1 ≤ L i) (hJ : ∀ i, 0 < J i) :
    ∃ P₀ > (0:ℝ), ∀ P ≥ P₀, ∀ base tilted : Family → Budget,
    (∀ i, (base i).B₀ = B i ∧ (base i).J₀ = J i) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {p : Problem 2 State} (u : Development p)
      (q : Family → Chart) (t₀ : Family → ℝ) (l h : Family → Strip.Point 2),
      (∀ j : Axis, p.period j = 2*Real.pi) →
      (∀ i : Family, |t₀ i-i.τ/ε| ≤ A i) → (∀ i, 0 < t₀ i) →
      (∀ i, ∀ j : Axis, Function.Periodic (q i).Φ ((2*Real.pi) • dy j)) →
      (∀ i, Source u (q i) (t₀ i) ε (i.k/2) ((timingData i).curvature/4) (L i) (l i) (h i)) →
      (∀ i, OpenPencil u (q i) (t₀ i) i ε P (base i) (tilted i) (l i) (h i)) →
      ∃ T X, FourGraphs u q t₀ ε P T X ∧
        ∀ i, ∃ a b : Strip.Point 2, ∃ r > (0:ℝ), Icc a b ⊆ Icc (l i) (h i) ∧
          a 0 = -r ∧ b 0 = r ∧ (∀ j : Fin 2, a j.succ = 0) ∧
          (∀ j : Fin 2, b j.succ = 2*Real.pi) ∧
          Nonempty (CenteredPencil u (q i) (t₀ i) i ε (ε*P) (tilted i) a b (T i) (X i)) := by
  obtain ⟨P₀,hP₀,bound⟩ := low_order_threshold L B J hL hJ
  refine ⟨P₀,hP₀,?_⟩
  intro P hP base tilted same
  let w := lowOrderSetup L base hL (fun j => (hJ j).trans_eq (same j).2.symm)
  have fee (i : Family) : (w i).prices.threshold i ≤ P := bound P hP base same i
  filter_upwards [entrance_order A,eventually_all.mpr
    (fun i => (w i).cover_supported i (fee i) (tilted i))] with ε order ready
  intro p u q t₀ l h periods near start per source trials
  choose data sub using fun i =>
    (trials i).tested_subcell (w := w i) (start i) periods (per i) (source i)
  choose hi T X cap graph centers using fun i => ready i (data i)
  refine ⟨T,X,⟨fun i => ⟨_,_,(data i).flat.pos,cap i,graph i⟩,?_⟩,fun i =>
    ⟨_,_,_,(data i).positive,sub i,(data i).left,(data i).right,(data i).lo,(data i).up,centers i⟩⟩
  intro i j hij y z
  exact order i j hij _ _ _ _ (near i) (near j)
    ((data i).flat.pos.trans_le ((graph i).bounds y).1)
    (((graph j).bounds z).2.trans (cap j))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.graphs_after_tilt_supported

noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open FullBoundary (Development)
open Regional (planeProblem)
open MHD.Linearized (timingData)
open CartesianEnergy (perturbedProblem)
open OrderChoice (Setup)
open MHD.PressureWord.Top.Joint.Fiber (OpenPencil FourGraphs Budget CenteredPencil graphs_after_tilt_supported)

/-- This form uses the original low comparison of order 13, even when
the derivative order of the four high cells was chosen later. The
hypothesis on open pencils uses one underlying field and four clocks.
Their absolute entrance times and transverse periods come from that field. -/
theorem OrderChoice.Setup.graphs_from_measured_supported (p : Setup) (L B₀ : Family → ℝ)
    (hL : ∀ i, 1 ≤ L i) :
    ∃ P₀ > (0:ℝ), ∀ P ≥ P₀, ∀ base tilted : Family → Budget,
    (∀ i, (base i).B₀ = B₀ i ∧ (base i).J₀ = p.K i) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P' : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
      (w : ∀ i, Reference ε 1 p.R U τ a x i),
      p.cell N q ε F p₀ P' T U τ a x d →
      let B := fun i => box ε (τ i) p.label
      let f := fun i => chart u (w i) p.ρ
      (∀ i, ∃ n Y Z A W X,
        HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
          Y Z p.J (p.O i) p.n₀ A W X (B i) u (w i)) →
      (∀ i, Dilation.Measured (B i) (f i) (w i) 13 (L i)) →
      (∀ i, OpenPencil u (f i) (B i).start i ε P (base i) (tilted i) (B i).lo (B i).hi) →
      ∃ S X, FourGraphs u f (fun i => (B i).start) ε P S X ∧
        ∀ i, ∃ lo hi : Strip.Point 2, ∃ r > (0:ℝ), Icc lo hi ⊆ Icc (B i).lo (B i).hi ∧
          lo 0 = -r ∧ hi 0 = r ∧ (∀ j : Fin 2, lo j.succ = 0) ∧
          (∀ j : Fin 2, hi j.succ = 2*Real.pi) ∧
          Nonempty (CenteredPencil u (f i) (B i).start i ε (ε*P) (tilted i) lo hi (S i) (X i)) := by
  let offset := fun i : Family => |(timingData i).σ| + 1
  obtain ⟨P₀,hP₀,cover⟩ :=
    graphs_after_tilt_supported L B₀ p.K offset hL (fun i => (p.constants i).2.2.2.1)
  refine ⟨P₀,hP₀,?_⟩
  intro P hP base tilted costs
  filter_upwards [cover P hP base tilted costs,p.measured_entrance L] with ε solve ready
  intro N q F p₀ P' T U τ a x d ξ u w cell B f high low trials
  obtain ⟨near,started,per,source⟩ := ready u w cell high low
  exact solve u f (fun i => (B i).start) (fun i => (B i).lo) (fun i => (B i).hi)
    (fun _ => rfl) near started per source trials

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.graphs_from_measured_supported
