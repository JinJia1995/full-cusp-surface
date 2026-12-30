import MHDFourCusp.PrefixEndSigns
import MHDFourCusp.EntranceCellSigns
import MHDFourCusp.HighRestrictionMass

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box event)
open Hierarchy (slope curvature EndSigns)

structure InitialSigns (b : Box) (f : PressureRows.Chart) (G m : ℝ) : Prop where
  upper : ∀ z ∈ Icc b.lo b.hi, curvature f (event b.start z) ≤ G
  left : ∀ z ∈ Icc b.lo b.hi, z 0 = b.lo 0 → slope f (event b.start z) ≤ -m
  right : ∀ z ∈ Icc b.lo b.hi, z 0 = b.hi 0 → m ≤ slope f (event b.start z)

theorem InitialSigns.transfer {B b : Box} {f g : PressureRows.Chart} {G m : ℝ}
    (h : InitialSigns B f G m) (hm : MatchesFace B f b g)
    (hb : b.lo = B.lo) (hh : b.hi = B.hi) :
    InitialSigns b g G m := by
  have eq (z : PressureEnergy.Space) (hz : z ∈ Icc B.lo B.hi) :
      g.J =ᶠ[𝓝 (event B.start z)] f.J :=
    (hm.state_germ z hz).mono fun _ h => congrArg (fun q : Q => q.2.1.1) h
  refine ⟨?_,?_,?_⟩
  · rw [hm.time, hm.cell]
    intro z hz
    change jet [normalIndex,normalIndex] g.J (event B.start z) ≤ G
    rw [(jet_congr (eq z hz) [normalIndex,normalIndex]).eq_of_nhds]
    exact h.upper z hz
  · rw [hm.time,hm.cell,hb]
    intro z hz hs
    change jet [normalIndex] g.J (event B.start z) ≤ -m
    rw [(jet_congr (eq z hz) [normalIndex]).eq_of_nhds]
    exact h.left z hz hs
  · rw [hm.time,hm.cell,hh]
    intro z hz hs
    change m ≤ jet [normalIndex] g.J (event B.start z)
    rw [(jet_congr (eq z hz) [normalIndex]).eq_of_nhds]
    exact h.right z hz hs

theorem InitialSigns.near {b : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {G m ε : ℝ}
    (h : InitialSigns b f G m) (hG : 0 < G)
    (hs : Strip b f v) (hn : Near b f ε) (hm : 2*ε^5 ≤ m) (hg : 2*ε^5 ≤ G) :
    EndSigns b f (2*G) :=
  hn.ends hs hG hm hg h.upper h.left h.right

open Cusp.FullBoundary
open MHD.Pressure
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open Regional
variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ}
  {C τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile} {i : Family}
  {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i}
  {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M K H V G I Z B₀ A : ℝ} {n₀ : ℕ} {B : Box}

theorem InitialSigns.of_incoming
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t)
    (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hc : Thin i ρ δ L ε) (hd : 0 < δ) (hw : δ ≤ ρ/4)
    (hp : StrongCompression i τ ρ L A B₀ u (actualChart u w ρ t))
    (hf : Fits ε (τ i) δ B)
    (c : Incoming q ρ δ L κ M K H V G I Z n₀ B u w) :
    InitialSigns B (chart u w ρ) (2*(Linearized.timingData i).curvature)
      (δ*(Linearized.timingData i).curvature/8) := by
  have hi : B.start ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    constructor <;> linarith only [hf.start,h.time.short,pow_pos h.time.pos 50]
  refine ⟨fun z hz => c.ends.upper B.start (left_mem_Icc.mpr B.time) z hz,?_,?_⟩
  · intro z hz hz0
    rw [space_event,hz0,hf.left,CartesianEnergy.bottom_zero]
    have hh := (faces h g hg hc hd hw hp hi (fun j => z j.succ)).1
    convert hh using 1 <;> ring
  · intro z hz hz0
    rw [space_event,hz0,hf.right,CartesianEnergy.top_zero]
    exact (faces h g hg hc hd hw hp hi (fun j => z j.succ)).2

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.InitialSigns.of_incoming
