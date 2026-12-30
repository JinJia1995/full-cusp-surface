import MHDFourCusp.EntranceShape

/-!
# Four pressure charts from one three-dimensional Cauchy datum

The charts already live in a single greatest development. They are
regular on open strips containing all four entrance slices. There
is no assumption of a solution on a prescribed spacetime region.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}

open MHD.CartesianEnergy (Localized SmallData)

structure FourEntrances (N q : ℕ) (ε D r R ρ L ζ F : ℝ) (p P : ℕ) (C : Family → ℝ)
    (T : ℝ → ℝ) (U : PlaneRays.Profile) (τ a x : Family → ℝ)
    (d : Development (planeProblem ε)) : Prop extends Prepared N q ε D r R ρ L ζ F p P C T U τ a x d where
  order : 6 ≤ N
  gain : 28 ≤ q
  time : EntranceTime ε C τ
  threshold : Threshold ε ρ ζ
  tolerance : 0 < ζ

namespace FourEntrances
variable (h : FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d)
include h

/-- Select the branch and the reference before the perturbation. -/
theorem family (i : Family) :
    ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
      ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
        Reference.UniformLocal d w (fixedSelection i) t (R/4) ζ ∧
        ∀ {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)},
          Arrival N q F p T U u → EntranceStrip N q ρ u d w t := by
  obtain ⟨w,hg,t,hw⟩ := h.charts i
  refine ⟨w,hg,t,hw,?_⟩
  intro ξ u hu
  have hm := h.threshold.error h.gain i
  refine ⟨hg.size,hm.trans_lt (by linarith only [h.threshold.labels]),
    fun _ hs => (h.time.control hs).1,?_⟩
  intro s hs b hb y
  exact h.entered h.order (by have := h.gain; omega) h.time h.tolerance
    (h.threshold.chart i) hg hw hu hs hb y

theorem simultaneous (loc : Localized ξ) (small : SmallData N P ε ξ)
    (hξ : ∀ z, Divergence.datumDiv ξ z = 0) :
    ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p T U u ∧
      ∀ i, ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
        ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
          EntranceStrip N q ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
          ∀ s ∈ interior (Times ε τ i), ∀ l, |l| < ρ/2 → ∀ y : Y 2,
            let f := actualChart u w ρ t
            let z := event s l y
            f.graph z ∈ u.dom ∧ Divergence.divB u.sol (f.graph z) = 0 ∧
            ContDiffAt ℝ ∞ f.Φ z ∧ ContDiffAt ℝ ∞ f.U z ∧
            f.WithGap w.origin (f.graph z) t.δ ∧
            forward u.sol t.e.ℓ w.origin (f.graph z) = z ∧
            lower i * (ε*(τ i-s)+l^2) ≤ f.J z ∧ f.J z ≤ upper i * (ε*(τ i-s)+l^2) := by
  obtain ⟨u,hu⟩ := h.stability ξ loc small hξ
  refine ⟨u,hu,fun i => ?_⟩
  obtain ⟨w,hg,t,hw,hh⟩ := h.family i
  have g := hh hu
  refine ⟨w,hg,t,g,hw.gap,?_⟩
  intro s hs l hl y
  have hs' : s ∈ Times ε τ i := interior_subset hs
  have ho := g.old hs' hl.le y
  have hv := g.points _ hs' _ ho.1.le y
  obtain ⟨hp,he,hf,_⟩ := g.at_level hs hl y
  let f := actualChart u w ρ t
  have hc : f.graph (event s l y) = w.base (s,oldLabel u w ρ s l y) y := by
    rw [← he]; exact hp.center
  have ha : ContDiffAt ℝ ∞ f.graph (event s l y) :=
    contDiffAt_id.add ((hf.sub PressureRows.label.contDiff.contDiffAt).smul contDiffAt_const)
  have hb : ContDiffAt ℝ ∞ f.U (event s l y) := by
    have hh : ContDiffAt ℝ ∞ u.sol (f.graph (event s l y)) := by rw [hc]; exact hv.smooth
    exact hh.comp _ ha
  refine ⟨hc.symm ▸ hv.inside,?_,hf,hb,?_,?_,g.shape hg h.threshold h.gain hs hl y⟩
  · change Divergence.divB u.sol (f.graph _) = _
    rw [hc]
    exact hv.magnetic
  · change f.WithGap _ (f.graph _) _
    rw [hc]
    exact hp
  · change forward _ _ _ (f.graph _) = _
    rw [hc]; exact he

end FourEntrances

theorem four_entrances (hN : 6 ≤ N) (hq : 28 ≤ q) :
    ∃ (D r R ρ L ζ F : ℝ) (p P : ℕ) (C : Family → ℝ), 0 < D ∧ 0 < r ∧
      R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧ 0 < L ∧ 0 < ζ ∧ 0 < F ∧
      0 < P ∧ (∀ i, 0 < C i) ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
        FourEntrances N q ε D r R ρ L ζ F p P C T U τ a x d := by
  obtain ⟨D,r,R,ρ,L,ζ,F,p,P,C,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,h⟩ :=
    prepare (q := q) hN (by omega)
  refine ⟨D,r,R,ρ,L,ζ,F,p,P,C,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,?_⟩
  filter_upwards [h,threshold hρ.1 hζ,before C] with ε he ht hb
  obtain ⟨T,U,τ,a,x,d,hg⟩ := he
  exact ⟨T,U,τ,a,x,d,hg,hN,hq,hb hg.ready,ht,hζ⟩

end MHDFourCusp.Terminal
end
