import MHDFourCusp.GeneralEntranceInverse

/-!
# The smooth plane state and the positive pressure derivative
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}

variable {m : ℝ} {q : Point}


def pressureMap (i : Family) (b ε a r : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) (q : Point) := (q.1,originalLabel i b ε a r d U z q)

def planePosition (i : Family) (b ε a r : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) := X U i ∘ pressureMap i b ε a r d U z

def planeState (i : Family) (b ε a r : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) := pulled U (X U i) ∘ pressureMap i b ε a r d U z

variable (h : Inlet c i b ε w r B J t a x d R U z N)
include h

theorem Inlet.original (hq : q ∈ opening J r t) :
    let y := originalLabel i b ε a r d U z q
    |y-a| ≤ w ∧ Attained R U i q.1 y ∧ 0 < spacing (X U i) (q.1,y) ∧
    Mixed.Bounds i U (X U i) (q.1,y) N 3 B ε ∧
    ‖planeState i b ε a r d U z q-background b‖ ≤ B*ε ∧
    |planePosition i b ε a r d U z q-x| < c.W := by
  intro y
  have inside : y ∈ Ioo (a-r) (a+r) := (h.leaf (Ioo_subset_Ico_self hq.1) hq.2).1
  have hy : |y-a| ≤ w := (abs_lt.mpr ⟨by linarith only [inside.1],
    by linarith only [inside.2]⟩).le.trans h.radius.2
  exact ⟨hy,(h.band.strip q.1 ⟨(sub_le_sub_left h.radius.2 t).trans hq.1.1.le,hq.1.2⟩ y hy).2.2⟩

theorem Inlet.smooth (hq : q ∈ opening J r t) :
    ContDiffAt ℝ ∞ (planePosition i b ε a r d U z) q ∧
    ContDiffAt ℝ ∞ (planeState i b ε a r d U z) q := by
  have att := (h.original hq).2.1
  let y := pressureMap i b ε a r d U z q
  have sm : ContDiffAt ℝ ∞ (pressureMap i b ε a r d U z) q :=
    contDiffAt_fst.prodMk (h.label_smooth hq)
  have hx : ContDiffAt ℝ ∞ (X U i) y := att.travel.smooth
  have huv : ContDiffAt ℝ ∞ (pulled U (X U i)) y :=
    (h.bg.smooth (graph (X U i) y) att.below).self_of_nhds.comp y (contDiffAt_fst.prodMk hx)
  exact ⟨hx.comp q sm,huv.comp q sm⟩

theorem Inlet.jac_bounds (hq : q ∈ opening J r t) :
    let y := pressureMap i b ε a r d U z q
    ratio i d/2 ≤ jac i b ε U y ∧ jac i b ε U y ≤ 3*ratio i d/2 := by
  intro y
  have lab : |y.2-a| ≤ r := by
    have h' : y.2 ∈ Ioo (a-r) (a+r) := (h.leaf (Ioo_subset_Ico_self hq.1) hq.2).1
    exact abs_le.mpr ⟨by linarith only [h'.1],by linarith only [h'.2]⟩
  have hu : y.1 ∈ Ico (t-w) t := ⟨(sub_le_sub_left h.radius.2 t).trans hq.1.1.le,hq.1.2⟩
  have step := h.band.slope_price h.bg h.hb h.order h.tip h.cost.reciprocal h.scale hu
    (lab.trans h.radius.2)
  have fee := step.trans ((add_le_add (mul_le_mul_of_nonneg_right (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left lab h.price.le)
        (mul_le_mul_of_nonneg_left (show t-y.1 ≤ r by
          change t-q.1 ≤ r; linarith only [hq.1.1]) h.price.le)) le_rfl)
        (zero_lt_one.trans h.cost.one).le) le_rfl).trans h.slope)
  let v := Commuted.L (rayPressure i U) y/(ε*pivot i b d)
  have bounds : |v-1| ≤ 1/2 := fee
  have same : jac i b ε U y = ratio i d * v := by
    unfold v jac
    rw [pivot_eq,← mul_assoc,← div_div _ _ (ratio i d),mul_div_cancel₀ _ (ratio_pos i d).ne']
  rw [same]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left (abs_le.mp bounds).1 (ratio_pos i d).le],
    by linarith only [mul_le_mul_of_nonneg_left (abs_le.mp bounds).2 (ratio_pos i d).le]⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Inlet.original
#print axioms MHDFourCusp.MHD.General.Inlet.smooth
#print axioms MHDFourCusp.MHD.General.Inlet.jac_bounds
