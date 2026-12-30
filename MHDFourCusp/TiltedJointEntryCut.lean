import MHDFourCusp.TiltedJointEntryMeasured
import MHDFourCusp.TiltedJointBalance

/-!
# Cauchy entrance to the actual joint cut

For every centered clock obeying the physical slope bound, we control
the initial value of the very same Cut.energy as in the balance. The
energy threshold is uniform in the center, slope and Cauchy datum.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles Slope)
open PressureRows (Chart)
open PressureEnergy (Box event)
open CartesianEnergy (perturbedProblem bottom)
open MHDFourCusp.Terminal (Reference fixedSelection)
open MHDFourCusp.Terminal.ClockVariation (Fits cutoff)
open MHDFourCusp.Terminal.EntranceCell (HighCell chart rangeSet MatchesFace)
open MHDFourCusp.Terminal.EntranceCell.OrderChoice (Setup)
open MHDFourCusp.Terminal.EntranceCell.Dilation (Measured)
open Fiber (uniformClockCost torusProfile)
open Divergence (dt)

/-- Specialize the current calculation without a regularity hypothesis
on the affine clock at positive times. -/
theorem cut_price {ε M H A Δ : ℝ} {b : Box} {k : Cut}
    (he : ε ∈ Ioc 0 1) (hN : 23 ≤ k.N)
    (hl : b.lo = bottom (Δ*ε^2)) (hu : b.hi = CartesianEnergy.top (Δ*ε^2))
    (hχ : b.χ = cutoff (Δ*ε^2)) (ht : k.t = Cartesian.time 2)
    (u : ∀ z : Cell b, Input k.q k.F k.cut k.ν k.N ε M H A (event 0 z)) :
    k.energy b (cutMinimum b (k.q.J ∘ k.F)) 0 ≤ initialCost k.N M H A Δ * ε^2 := by
  have hz (z : Cell b) : k.t (event 0 z) = 0 := by
    rw [ht]
    change Cartesian.time 2 (Fiber.atLabel 0 z) = 0
    simp [Cartesian.time,Fiber.atLabel,dt,Cartesian.e]
  exact parts_price (q := k.q) (t := k.t) (d₀ := k.d₀) (g := k.g)
    (cut := k.cut) (ν := k.ν) (aux := k.auxFlux) he hN hl hu hχ (fun _ => rfl) hz u

/-- The same amplitude threshold works for every allowed choice of
the actual matching chart, the clock and the multiplier profile.
The height and shape of the slope pencil are not used to set B₀. -/
theorem uniform_entry (p : Setup) (i : Family) {n N : ℕ} {r E : ℝ} (A Δ : ℝ)
    (hN : 23 ≤ N) (hn : N ≤ n) (hr : 0 < r) (hE : 0 < E) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {Y Z W X L C : ℝ} {q : ℕ}
      {U : PlaneRays.Profile} {τ a x : Family → ℝ}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 p.R U τ a x i} {B b : Box} {f : Chart}
      {G L₁ H₁ c Λ ν₀ d : ℝ} {cut : ℝ → ℝ} {v : Slope},
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
        Y Z p.J (p.O i) p.n₀ A W X B u w →
      Fits ε (τ i) p.δ B → Measured B (chart u w p.ρ) w 13 L →
      B.On (fun t => ∀ α : Word, α.length ≤ 13 →
        ‖(jet α (state (chart u w p.ρ)) t).2.2‖ ≤ (C+1)*ε^2) →
      MatchesFace B (chart u w p.ρ) B f → f.e = (fixedSelection i).e.scaled ε →
      (∀ y : Cell b, Smooth f (event B.start y)) →
      b.lo = bottom (Δ*ε^2) → b.hi = CartesianEnergy.top (Δ*ε^2) → b.χ = cutoff (Δ*ε^2) →
      LowerMatrix.Plan G L₁ H₁ c Λ ν₀ Δ → LowerMatrix.Profile cut (Δ*ε^2) →
      ε*d ≤ 1/12 → ‖v‖ ≤ d → ∀ z : Angles,
      let k : Cut := ⟨f,Cartesian.time 2,B.start • dt,lowerLapse (torusProfile z d v) ε,cut,ν₀/ε,N⟩
      (∀ y ∈ Icc B.lo B.hi, let t := event B.start y
        SmallCoefficient.Low f t ε p.J ∧ dist (f.U t) MHD.rest ≤ r/2 ∧
        ‖(state f t).2.1.2‖ ≤ 1/2) ∧
      (∀ y y' : Cell b, y.val 0 = y'.val 0 →
        |f.J (event B.start y) - f.J (event B.start y')| ≤ ε^5) ∧
      (∀ y : Cell b, Metric.closedBall (LowerMatrix.normalized ε (state f (event B.start y)))
        (ε^4) ⊆ rangeSet (p.κ i) stateRadius) ∧
      (∀ y : Cell b, ∀ α : Word, α.length ≤ 13 →
        ‖jet α (LowerMatrix.normalized ε ∘ state f ∘ k.F) (event 0 y)‖ ≤
          uniformClockCost 13 (max L (C+1))) ∧
      k.energy b (cutMinimum b (k.q.J ∘ k.F)) 0 < E := by
  obtain ⟨_,_,M,H,test⟩ := fixed_region p i
  have margin : ∀ᶠ ε : ℝ in 𝓝 0, Δ*ε^2 < p.δ :=
    (show ContinuousAt (fun e : ℝ => Δ*e^2) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using p.label)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,incoming p hr,angular_small,
    initial_small N M H (uniformClockCost n A) Δ hE,
    margin.filter_mono nhdsWithin_le_nhds] with ε he entry ang fee width
  intro Y Z W X L C q U τ a x ξ u w B b f G L₁ H₁ c Λ ν₀ d cut v
    cell fit low res matched row smooth hl hu hχ plan prof hs hv z k
  have sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi := by
    rw [hl,hu,fit.left,fit.right]
    exact CartesianEnergy.cells width.le
  obtain ⟨atFace,osc⟩ := entry cell fit low matched
  have words (y : Cell b) :
      (∀ α : Word, α.length ≤ 13 →
        ‖jet α (LowerMatrix.normalized ε ∘ state f ∘ k.F) (event 0 y)‖ ≤
          uniformClockCost 13 (max L (C+1))) ∧
      Input f k.F cut (ν₀/ε) N ε M H (uniformClockCost n A) (event 0 y) := by
    have h := atFace y (sub y.property)
    exact read_words (p := p) z he hs hv hn cell low res matched row plan prof test (sub y.property)
      (smooth y) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  refine ⟨?_,?_,fun y => (atFace y (sub y.property)).2.2.2.2.2,
    fun y => (words y).1,?_⟩
  · intro y hy t
    have h := atFace y hy
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro y y' eq
    exact (osc ⟨y,sub y.property⟩ ⟨y',sub y'.property⟩ eq).trans ang.2
  · exact (cut_price (k := k) he hN hl hu hχ rfl (fun y => (words y).2)).trans_lt fee

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.cut_price
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.uniform_entry
