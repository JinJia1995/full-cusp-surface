import MHDFourCusp.TiltedContactSlope
import MHDFourCusp.Timing
import MHDFourCusp.EntrancePeriodic

/-!
# Spacelike extensions of the slab past regular first points

For positive δ the graph stays flat where the sum of the time
and position gaps is at most δ. The small permitted height h is
selected after δ. Neither of these constants is part of the
initial-data condition.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.Cauchy.FirstLimit
open Cusp Cartesian FullAtlas Set Filter Topology

def gap (T X : Y 2 → ℝ) (t x : ℝ) (y : Y 2) := T y-t+|x-X y|

def ledge (T X : Y 2 → ℝ) (t δ h : ℝ) : Height :=
  fun x y => t+min h (max 0 ((gap T X t x y-δ)/16))

variable {T X : Y 2 → ℝ} {δ h t x : ℝ} {y : Y 2}

theorem admissible (per : TorusPeriodic T) (repeatX : ∀ i y, X (Terminal.turn i y) = X y)
    (time : ∀ y z, T y-T z ≤ 9/16*dist y z)
    (position : ∀ y z, |X y-X z| ≤ ‖y-z‖)
    (ht : 0 < t) (δ : ℝ) (hh : 0 < h) : Admissible (ledge T X t δ h) := by
  refine ⟨fun x y => add_pos_of_pos_of_nonneg ht (le_min hh.le (le_max_left _ _)),?_,?_⟩
  · intro i p
    have yr : transverse (shift i p) = Terminal.turn i (transverse p) := by
      obtain ⟨s,x,y,rfl⟩ : ∃ s x y, p = event s x y := ⟨_,_,_,(event_coordinates p).symm⟩
      rw [← Terminal.turn_event,transverse_event,transverse_event]
    have xr : longitudinal 2 (shift i p) = longitudinal 2 p :=
      congrArg Prod.snd (Regional.planeProj_shift i p)
    have tp : T (Terminal.turn i (transverse p)) = T (transverse p) := by
      have e : (2*Real.pi) • (Pi.single i 1 : Y 2) = Pi.single i (2*Real.pi) := by
        funext j
        by_cases h : j = i <;> simp [Pi.single_apply,h]
      rw [Terminal.turn,e,per i _]
    simp only [top,ledge,gap,xr,yr,tp,repeatX]
  intro p q
  let y := transverse p
  let z := transverse q
  let x := longitudinal 2 p
  let u := longitudinal 2 q
  let a := fun x y => (gap T X t x y-δ)/16
  let D := 9/16*dist p q
  have hd : 0 ≤ D := by unfold D; positivity
  obtain ⟨dx,dy⟩ := CuspRoof.section_dist p q
  have dT := (time y z).trans (mul_le_mul_of_nonneg_left
    (show dist y z ≤ dist p q from (dist_eq_norm y z).trans_le dy) (by norm_num : (0:ℝ) ≤ 9/16))
  have dX := (position z y).trans (by rw [norm_sub_rev]; exact dy : ‖z-y‖ ≤ dist p q)
  have dg : a x y ≤ D+a u z := by
    change |x-u| ≤ dist p q at dx
    dsimp only [a,gap,D]
    linarith only [dx,dT,dX,abs_sub_le x u (X y),abs_sub_le u (X z) (X y),
      dist_nonneg (x := p) (y := q)]
  have mx : max 0 (a x y) ≤ D+max 0 (a u z) := by
    rw [← max_add_add_left]
    exact max_le_max (by simpa using hd) dg
  have mn : min h (max 0 (a x y)) ≤ D+min h (max 0 (a u z)) := by
    rw [← min_add_add_left]
    exact min_le_min (le_add_of_nonneg_left hd) mx
  change t+min h (max 0 (a x y)) - (t+min h (max 0 (a u z))) ≤ D
  linarith only [mn]

theorem longer (hh : 0 < h) (near : δ < gap T X t x y) :
    t < ledge T X t δ h x y :=
  lt_add_of_pos_right _ (lt_min hh ((div_pos (sub_pos.mpr near) (by norm_num : (0:ℝ) < 16)).trans_le
    (le_max_right _ _)))

theorem away {s : ℝ} (hs : t ≤ s) (inward : s < ledge T X t δ h x y) :
    δ < gap T X t x y ∧ s < t+h := by
  have price := inward.trans_le (add_le_add_left (min_le_right _ _) _)
  have test : 0 < max 0 ((gap T X t x y-δ)/16) := (lt_add_iff_pos_right t).mp (hs.trans_lt price)
  have pos := (lt_max_iff.mp test).resolve_left (lt_irrefl _)
  exact ⟨by linarith only [pos],inward.trans_le (add_le_add_left (min_le_left _ _) _)⟩

end MHDFourCusp.Cauchy.FirstLimit
end
#print axioms MHDFourCusp.Cauchy.FirstLimit.admissible
