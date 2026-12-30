import MHDFourCusp.TiltedChartPencil

/-!
# Retaining the actual differential order of the clock family

The flat history and each tilted history on the same subcell carry
the order of the canonical estimate. The positions are the periodic
representatives used in the underlying physical atlas.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology
open FullBoundary (Problem Development)
open FullCover (Angles Slope)
open PressureRows (Chart Axis dy)

variable {P : Problem 2 State}

def OrderedPencil (u : Development P) (q : Chart) (t₀ : ℝ) (i : Family) (ε d : ℝ)
    (flat tilted : Budget) (l h : Strip.Point 2) (N : ℕ) : Prop :=
  ∃ (a b : Strip.Point 2) (r : ℝ), 0 < r ∧ Icc a b ⊆ Icc l h ∧ a 0 = -r ∧ b 0 = r ∧
    (∀ j : Fin 2, a j.succ = 0) ∧ (∀ j : Fin 2, b j.succ = 2*Real.pi) ∧
    (∃ t : Trial u q t₀ i ε (fun _ : Icc a b => 1) flat,
      t.N = N ∧ ∀ j : Axis, Function.Periodic t.q.Φ ((2*Real.pi) • dy j)) ∧
    ∀ (z : Angles) (p : Slope), ‖p‖ ≤ ε*d →
      ∃ t : Trial u q t₀ i ε (fun y : Icc a b => History.speed (ε*d) p (offset z y)) tilted,
        t.N = N ∧ ∀ j : Axis, Function.Periodic t.q.Φ ((2*Real.pi) • dy j)

theorem OrderedPencil.forget {u : Development P} {q : Chart} {t₀ ε d : ℝ} {i : Family}
    {flat tilted : Budget} {l h : Strip.Point 2} {N : ℕ}
    (x : OrderedPencil u q t₀ i ε d flat tilted l h N) : OpenPencil u q t₀ i ε d flat tilted l h := by
  obtain ⟨a,b,r,hr,sub,left,right,lo,hi,⟨t,_⟩,every⟩ := x
  refine ⟨a,b,r,hr,sub,left,right,lo,hi,⟨t⟩,?_⟩
  intro z p hp
  obtain ⟨s,_⟩ := every z p hp
  exact ⟨s⟩

/-- A selection from this very pencil, preserving both the differential
order and periodicity, including for the choice of slope made later. -/
theorem OrderedPencil.select {u : Development P} {q : Chart} {t₀ ε d : ℝ} {i : Family}
    {w : Setup} {v : Budget} {l h : Strip.Point 2} {N : ℕ}
    (x : OrderedPencil u q t₀ i ε d w.base v l h N)
    (started : 0 < t₀) (periods : ∀ j : Axis, P.period j = 2*Real.pi)
    (per : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j))
    (source : Source u q t₀ ε w.c w.k w.K l h) :
    ∃ data : Tested u q t₀ i ε d w v, Icc data.a data.b ⊆ Icc l h ∧
      data.flat.N = N ∧ (∀ j : Axis, Function.Periodic data.flat.q.Φ ((2*Real.pi) • dy j)) ∧
      ∀ z p hp, let t := data.clocks z p hp
        t.N = N ∧ ∀ j : Axis, Function.Periodic t.q.Φ ((2*Real.pi) • dy j) := by
  obtain ⟨a,b,r,hr,sub,left,right,lo,hi,⟨t,ht,pt⟩,every⟩ := x
  choose stages order periodic using every
  exact ⟨⟨a,b,r,hr,left,right,lo,hi,source.restrict sub,t,started,periods,
    faceValues_of_periodic t₀ per,stages⟩,sub,ht,pt,
    fun z p hp => ⟨order z p hp,periodic z p hp⟩⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.OrderedPencil.forget
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.OrderedPencil.select
