import MHDFourCusp.TiltedChartEntryBend

/-!
# Recovering the entrance curvature of the source pressure graph

First remove the clock using only its trace on the closed entrance
cell. Then compare the two physical graphs at the single label in
question. In particular, source smoothness and agreement of the field
are not needed at the other labels, even for a point on a face.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart db)
open Divergence (dt)
open scoped ContDiff

variable {a b : Strip.Point 2} {P : Problem 2 State} {u : Development P}
  {q₀ : Chart} {t₀ ε : ℝ} {i : Family} {g : Icc a b → ℝ} {w : Budget}

/-- Equality at the entrance, together with a common physical germ,
identifies the whole local spacing field, not merely its value. -/
theorem Trial.source_germ (d : Trial u q₀ t₀ i ε g w) (y : Icc a b)
    (smooth : Smooth q₀ (atLabel t₀ y))
    (field : q₀.u =ᶠ[𝓝 (q₀.graph (atLabel t₀ y))] u.sol) :
    d.q.J =ᶠ[𝓝 (atLabel t₀ y)] q₀.J := by
  have hd := d.data 0 ⟨le_rfl,d.pos⟩ y
  simp only [d.clock,zero_mul,add_zero] at hd
  have meet : d.q.graph (atLabel t₀ y) = q₀.graph (atLabel t₀ y) := by
    simp only [Chart.graph,d.initial y]
  have agree : d.q.u =ᶠ[𝓝 (d.q.graph (atLabel t₀ y))] q₀.u :=
    hd.2.2.2.2.2.trans (by rw [meet]; exact field.symm)
  have germ := chart_germ_at_meeting (by rw [d.row]) hd.1 smooth (d.initial y) agree
  exact (germ.fderiv (𝕜 := ℝ)).mono fun _ h => DFunLike.congr_fun h db

/-- Equality on the cell can be differentiated in any spatial
direction, even when the two copies of the cell are at different times. -/
private theorem shift_letter {f h : Point → ℝ} {s t : ℝ}
    (sides : ∀ j, a j < b j)
    (hf : ∀ x : Icc a b, ContDiffAt ℝ ∞ f (atLabel s x))
    (hh : ∀ x : Icc a b, ContDiffAt ℝ ∞ h (atLabel t x))
    (eq : ∀ x : Icc a b, f (atLabel s x) = h (atLabel t x))
    (j : Fin 3) (y : Icc a b) :
    step (some j) f (atLabel s y) = step (some j) h (atLabel t y) := by
  have cell : UniqueDiffOn ℝ (Icc a b) := by
    rw [← Set.pi_univ_Icc]
    exact UniqueDiffOn.univ_pi _ _ _ (fun k => uniqueDiffOn_Icc (sides k))
  have agree : EqOn (f ∘ atLabel s) (h ∘ atLabel t) (Icc a b) := fun x hx => eq ⟨x,hx⟩
  have line (τ : ℝ) : HasFDerivAt (atLabel τ) (Cartesian.spatial 2) y.val :=
    (Cartesian.spatial 2).hasFDerivAt.const_add (τ • dt)
  have df := ((hf y).differentiableAt (by simp)).hasFDerivAt.comp y.val (line s)
  have dh := ((hh y).differentiableAt (by simp)).hasFDerivAt.comp y.val (line t)
  have deriv := cell.eq y.property df.hasFDerivWithinAt
    (dh.hasFDerivWithinAt.congr' agree y.property)
  have letter := DFunLike.congr_fun deriv (Pi.single j 1)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Cartesian.spatial_single] at letter
  exact letter

/-- Every spatial entrance word may be evaluated in the original
chart. There is no analogous assumption on the time letter. -/
theorem Trial.source_spatial_jet (d : Trial u q₀ t₀ i ε g w) (y : Icc a b)
    (smooth : Smooth q₀ (atLabel t₀ y))
    (field : q₀.u =ᶠ[𝓝 (q₀.graph (atLabel t₀ y))] u.sol) (β : List (Fin 3)) :
    jet (β.map some) (d.q.J ∘ d.F) (atLabel 0 y) = jet (β.map some) q₀.J (atLabel t₀ y) := by
  have shift {f h : Point → ℝ}
      (hf : ∀ x : Icc a b, ContDiffAt ℝ ∞ f (atLabel 0 x))
      (hh : ∀ x : Icc a b, ContDiffAt ℝ ∞ h (atLabel t₀ x))
      (eq : ∀ x : Icc a b, f (atLabel 0 x) = h (atLabel t₀ x)) :
      jet (β.map some) f (atLabel 0 y) = jet (β.map some) h (atLabel t₀ y) := by
    induction β generalizing f h with
    | nil => exact eq y
    | cons j β ih =>
      rw [List.map_cons,jet_cons,jet_cons]
      exact ih (fun x => step_smooth (hf x) (some j)) (fun x => step_smooth (hh x) (some j))
        (shift_letter d.sides hf hh eq j)
  refine Eq.trans ?_ (jet_congr (d.source_germ y smooth field) _).eq_of_nhds
  refine shift (d.spacing_smooth 0 ⟨le_rfl,d.pos⟩) ?_ ?_
  · intro x
    have hd := (d.data 0 ⟨le_rfl,d.pos⟩ x).1
    simp only [d.clock,zero_mul,add_zero] at hd
    exact step_smooth hd.graph normalIndex
  · intro x
    simp only [Function.comp_apply,d.clock,zero_mul,add_zero]

theorem Trial.source_bend (d : Trial u q₀ t₀ i ε g w) (y : Icc a b)
    (smooth : Smooth q₀ (atLabel t₀ y))
    (field : q₀.u =ᶠ[𝓝 (q₀.graph (atLabel t₀ y))] u.sol) :
    jet [some 0,some 0] (d.q.J ∘ d.F) (atLabel 0 y) =
      jet [some 0,some 0] q₀.J (atLabel t₀ y) :=
  d.source_spatial_jet y smooth field [0,0]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Trial.source_germ
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Trial.source_bend
