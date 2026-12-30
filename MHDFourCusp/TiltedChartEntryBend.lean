import MHDFourCusp.TiltedChartLiftGerm
import MHDFourCusp.TiltedChartJetBound

/-!
# The entrance curvature is independent of the trial clock

The clock maps agree on the closed entrance cell, not necessarily on a
neighbourhood of it. Uniqueness of the spatial derivative within that
cell gives agreement of every spatial word, including at its corners.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart)
open Divergence (dt)
open scoped ContDiff

variable {a b : Strip.Point 2}

private theorem closed_entry_jet {f h : Point → ℝ}
    (sides : ∀ j, a j < b j)
    (hf : ∀ y : Icc a b, ContDiffAt ℝ ∞ f (atLabel 0 y))
    (hh : ∀ y : Icc a b, ContDiffAt ℝ ∞ h (atLabel 0 y))
    (eq : ∀ y : Icc a b, f (atLabel 0 y) = h (atLabel 0 y))
    (β : List (Fin 3)) (y : Icc a b) :
    jet (β.map some) f (atLabel 0 y) = jet (β.map some) h (atLabel 0 y) := by
  induction β generalizing f h with
  | nil => exact eq y
  | cons j β ih =>
    rw [List.map_cons,jet_cons,jet_cons]
    refine ih (fun z => step_smooth (hf z) _) (fun z => step_smooth (hh z) _) ?_
    intro z
    have cell : UniqueDiffOn ℝ (Icc a b) := by
      rw [← Set.pi_univ_Icc]
      exact UniqueDiffOn.univ_pi _ _ _ (fun k => uniqueDiffOn_Icc (sides k))
    have agree : EqOn (f ∘ atLabel 0) (h ∘ atLabel 0) (Icc a b) :=
      fun x hx => eq ⟨x,hx⟩
    have L : HasFDerivAt (atLabel 0) (Cartesian.spatial 2) z.val :=
      (Cartesian.spatial 2).hasFDerivAt.const_add ((0 : ℝ) • dt)
    have df := ((hf z).differentiableAt (by simp)).hasFDerivAt.comp z.val L
    have dh := ((hh z).differentiableAt (by simp)).hasFDerivAt.comp z.val L
    have D := cell.eq z.property df.hasFDerivWithinAt
      (dh.hasFDerivWithinAt.congr' agree z.property)
    have letter := DFunLike.congr_fun D (Pi.single j 1)
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      Cartesian.spatial_single] at letter
    exact letter

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {t₀ ε : ℝ} {i : Family} {g g' : Icc a b → ℝ} {w v : Budget}

theorem Trial.same_entry_spatial_jet (d : Trial u q₀ t₀ i ε g w)
    (e : Trial u q₀ t₀ i ε g' v) (β : List (Fin 3)) (y : Icc a b) :
    jet (β.map some) (d.q.J ∘ d.F) (atLabel 0 y) =
      jet (β.map some) (e.q.J ∘ e.F) (atLabel 0 y) := by
  refine closed_entry_jet d.sides (d.spacing_smooth 0 ⟨le_rfl,d.pos⟩)
    (e.spacing_smooth 0 ⟨le_rfl,e.pos⟩) ?_ β y
  intro z
  simp only [Function.comp_apply,d.clock,e.clock,zero_mul,add_zero]
  exact (d.initial_spacing_germ e z).eq_of_nhds

theorem Trial.same_entry_bend (d : Trial u q₀ t₀ i ε g w)
    (e : Trial u q₀ t₀ i ε g' v) (y : Icc a b) :
    jet [some 0,some 0] (d.q.J ∘ d.F) (atLabel 0 y) =
      jet [some 0,some 0] (e.q.J ∘ e.F) (atLabel 0 y) :=
  d.same_entry_spatial_jet e [0,0] y

theorem Trial.entry_bend_of_flat (d : Trial u q₀ t₀ i ε g w)
    (flat : Trial u q₀ t₀ i ε (fun _ : Icc a b => 1) v) {k : ℝ}
    (curve : ∀ y : Icc a b, 2*k ≤ jet [some 0,some 0] (flat.q.J ∘ flat.F) (atLabel 0 y)) :
    ∀ y : Icc a b, 2*k ≤ jet [some 0,some 0] (d.q.J ∘ d.F) (atLabel 0 y) := by
  intro y
  rw [d.same_entry_bend flat y]
  exact curve y

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Trial.same_entry_spatial_jet
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Trial.entry_bend_of_flat
