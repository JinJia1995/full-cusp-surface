import FullCuspChoose

/-!
# Periodicity of the glued chart

A condition specifying which cuts have a zero is periodic, so the same
choice of a cut can be made on each lift of a point of the torus.
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullCurrent FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

open FullAtlas FullMixed
variable {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
  {k : Cuts (Parameter δ) 2 E}

theorem Cut.period_P (c : Cut b J i) (m : c.graph.Graph)
    (j : ℕ) (t a : ℝ) (l : Fin 2) :
    Function.Periodic (fun y => c.P m j t y a) (per l • (Pi.single l 1 : Plane)) := by
  intro y
  simp only [Cut.P,Cut.entry,Cut.coord,Parameter.d,modes_periodic _ l y]
  exact congrArg Prod.snd (liftJet_periodic m _ _ _ l y)

theorem Cut.period_H (c : Cut b J i) (l : Fin 2) :
    Function.Periodic c.H (per l • (Pi.single l 1 : Plane)) := by
  intro y
  simp only [Cut.H,cap,Parameter.d,modes_periodic _ l y]

theorem choose_congr {X : Type} {p q : X → Prop}
    (hp : ∃ j, p j) (hq : ∃ j, q j) (he : ∀ j, p j ↔ q j) : hp.choose = hq.choose := by
  have same : p = q := funext fun j => propext (he j)
  subst q
  rfl

namespace Matches
variable (M : Matches b c m k.toSeparate) (h : k.Covered)
include M

theorem periodic_pick (l : Fin 2) :
    Function.Periodic (pick h) (per l • (Pi.single l 1 : Plane)) := by
  intro y
  apply choose_congr
  intro j
  rw [M.top,M.pos]
  simp only [(c j).period_H l y]
  apply exists_congr
  intro a
  exact and_congr_right fun _ => iff_of_eq (congrArg (fun r => r = 0) ((c j).period_P (m j) 1 ((c j).H y) a l y))

theorem periodic_field (l : Fin 2) :
    Function.Periodic (Cuts.field h) (per l • e (some l.succ)) := by
  intro x
  unfold Cuts.field
  rw [transverse_shift,M.periodic_pick h l _,M.field]
  exact (c _).physical.periodic l x

theorem periodic_top (l : Fin 2) :
    Function.Periodic (T h) (per l • (Pi.single l 1 : Plane)) := by
  intro y
  unfold T
  rw [M.periodic_pick h l _,M.top]
  exact (c _).period_H l y

theorem periodic_pos (j : ℕ) (a : ℝ) (l : Fin 2) :
    Function.Periodic (fun y => (chart h).P j (T h y) y a)
      (per l • (Pi.single l 1 : Plane)) := by
  intro y
  change Cuts.pos h j (T h _) _ a = Cuts.pos h j (T h y) _ a
  unfold Cuts.pos glue
  rw [M.periodic_top h l _,M.periodic_pick h l _,M.pos]
  exact (c _).period_P (m _) _ _ _ _ _

theorem periodic_center (l : Fin 2) :
    Function.Periodic (chart h).center (per l • (Pi.single l 1 : Plane)) := by
  intro y
  apply (chart h).unique y _ (Ioo_subset_Icc_self ((chart h).inside _))
  exact ((M.periodic_pos h 1 _ l y).symm.trans ((chart h).zero _))

theorem periodic_location (l : Fin 2) :
    Function.Periodic (chart h).location (per l • (Pi.single l 1 : Plane)) := by
  intro y
  unfold Chart.location
  rw [M.periodic_center h l y]
  exact M.periodic_pos h 0 _ l y

end Matches
end
end Cusp.FullClock
