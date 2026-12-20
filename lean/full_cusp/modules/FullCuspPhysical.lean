import FullCuspNativeTransform
import FullCuspReflection

/-!
# Position and spacing on physical cuts

The functions on the full vector space are used for differentiation.
On every closed cut they return the original position and spacing.
Both have uniform derivative bounds on the open amplitude interval,
including at terminal time.
-/

namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent JetCalc
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

namespace Cut

variable (c : Cut b J i) (m : c.graph.Graph)

def Jphys : Coord → ℝ := reflected m ∘ tilted i.d

theorem Jphys_jet : c.IntervalJet m (fun v => v.1.2.1.1) (reflected m) := by
  intro s hs y a ha
  exact ⟨reflected_regular m hs ha y, fun _ hα => reflected_mixed m hs ha y hα⟩

theorem Jphys_eq
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) : c.Jphys m (t,y,a) = c.P m 1 t y a := by
  have hn := c.native_closed hτ hT narrow y t ht
  rw [first_J]
  unfold entry
  rw [c.coord_eq t y a (Ioc_subset_Icc_self hn)]
  exact reflected_value m hn y a

theorem Jphys_periodic (t a : ℝ) (j : Fin 2) :
    Function.Periodic (fun y => c.Jphys m (t,y,a))
      ((2*Real.pi) • (Pi.single j 1 : Plane)) := by
  intro y
  have hp : Function.Periodic i.d ((2*Real.pi) • (Pi.single j 1 : Plane)) :=
    modes_periodic _ j
  simp only [Jphys,Function.comp_apply,tilted,hp y]
  exact reflected_periodic m _ a j y

def Pphys : Coord → ℝ := reflectedPos m ∘ tilted i.d

theorem Pphys_jet : c.IntervalJet m Prod.snd (reflectedPos m) := by
  intro s hs y a ha
  exact ⟨reflectedPos_regular m hs ha y, fun _ hα => reflectedPos_mixed m hs ha y hα⟩

theorem Pphys_eq
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) : c.Pphys m (t,y,a) = c.P m 0 t y a := by
  have hn := c.native_closed hτ hT narrow y t ht
  unfold P
  unfold entry
  rw [c.coord_eq t y a (Ioc_subset_Icc_self hn)]
  exact reflectedPos_value m hn y a

theorem Pphys_periodic (t a : ℝ) (j : Fin 2) :
    Function.Periodic (fun y => c.Pphys m (t,y,a))
      ((2*Real.pi) • (Pi.single j 1 : Plane)) := by
  intro y
  have hp : Function.Periodic i.d ((2*Real.pi) • (Pi.single j 1 : Plane)) :=
    modes_periodic _ j
  simp only [Pphys,Function.comp_apply,tilted,hp y]
  exact reflectedPos_periodic m _ a j y

theorem Jphys_time
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r) :
    fderiv ℝ (c.Jphys m) (t,y,a) (1,0) =
      (c.entry m [none] t y a).1.2.1.1 / (1+i.d y) :=
  c.native_time m (c.Jphys_jet m) hτ hT narrow y t ht a ha

end Cut

theorem FrameData.Jphys_bound (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) :
    ∃ K > (0:ℝ), ∀ {δ : ℝ} {J : Init E} {i : Parameter δ}
      (c : Cut b J i) (m : c.graph.Graph), 160*Plane.T w x₀ *δ ≤ τ →
      ∀ y, ∀ t ∈ Icc (baseTime w x₀ τ) (c.H y),
      ∀ a ∈ Ioo (-g.ref.r) g.ref.r,
      ContDiffAt ℝ 12 (c.Jphys m) (t,y,a) ∧
      ∀ α : List (Cartesian.Index 2), α.length ≤ 12 →
        |mixed dir α (c.Jphys m) (t,y,a)| ≤ K := by
  obtain ⟨K,hK,test⟩ := b.native_bound hτ hT
  refine ⟨K,hK,?_⟩
  intro δ J i c m
  exact test c m Cut.component_le (c.Jphys_jet m)

theorem FrameData.Pphys_bound (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) :
    ∃ K > (0:ℝ), ∀ {δ : ℝ} {J : Init E} {i : Parameter δ}
      (c : Cut b J i) (m : c.graph.Graph), 160*Plane.T w x₀ *δ ≤ τ →
      ∀ y, ∀ t ∈ Icc (baseTime w x₀ τ) (c.H y),
      ∀ a ∈ Ioo (-g.ref.r) g.ref.r,
      ContDiffAt ℝ 12 (c.Pphys m) (t,y,a) ∧
      ∀ α : List (Cartesian.Index 2), α.length ≤ 12 →
        |mixed dir α (c.Pphys m) (t,y,a)| ≤ K := by
  obtain ⟨K,hK,test⟩ := b.native_bound hτ hT
  refine ⟨K,hK,?_⟩
  intro δ J i c m
  exact test c m (fun v => by rw [← Real.norm_eq_abs]; exact norm_snd_le v) (c.Pphys_jet m)

theorem Cut.flat_angular {hδ : 0 < δ} (c : Cut b J (flat hδ)) (m : c.graph.Graph)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r)
    (α : List (Cartesian.Index 2)) (hα : α.length ≤ 12) (ang : ∃ j : Fin 2, some j.succ ∈ α) :
    |mixed dir α (c.Jphys m) (t,y,a)| ≤ b.ξ J (flat hδ) * (g.ref.c/100) :=
  c.native_flat m (c.Jphys_jet m) hτ hT narrow y t ht a ha α hα ang

end
end Cusp.FullClock

#print axioms Cusp.FullClock.FrameData.Jphys_bound
#print axioms Cusp.FullClock.FrameData.Pphys_bound
#print axioms Cusp.FullClock.Cut.Jphys_eq
#print axioms Cusp.FullClock.Cut.Pphys_eq
#print axioms Cusp.FullClock.Cut.Jphys_time
#print axioms Cusp.FullClock.Cut.flat_angular
