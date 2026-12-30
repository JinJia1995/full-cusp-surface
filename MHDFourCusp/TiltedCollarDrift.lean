import MHDFourCusp.TiltedCollarGerm

/-!
# The ε²⁴ first-derivative reserve on the physical collar

Subtract the two differentiated implicit equations *before* dividing
by the current normal derivative. In particular no a priori small
bound for the incoming Cartesian pressure gradient is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel)
open PressureRows (Chart Eigen D db label forward pressureX jetAt)
open GraphVector.FixedWall (normal)
open scoped ContDiff

variable {q : Chart} {e : Eigen} {y : Strip.Point 2} {N : ℕ} {A ε t₀ t C : ℝ}

def jetCost (C : ℝ) := C*(12*C+6)
def driftCost (A C : ℝ) := 2*(A+2)*jetCost C

theorem jetCost_nonneg (hC : 0 ≤ C) : 0 ≤ jetCost C := by unfold jetCost; positivity

theorem jetCost_le (hA : 0 ≤ A) (hC : 0 ≤ C) : jetCost C ≤ driftCost A C := by
  unfold driftCost
  exact le_mul_of_one_le_left (jetCost_nonneg hC) (by linarith only [hA])

theorem sharpen {r : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (hC : 0 ≤ C)
    (hr : r ≤ 12*C*ε^41) : C/ε^17*(r+6*ε^50) ≤ jetCost C*ε^24 := by
  calc
    _ ≤ C/ε^17*((12*C+6)*ε^41) := mul_le_mul_of_nonneg_left (by
      linarith only [hr,pow_le_pow_of_le_one he.le he₁ (by decide : 41 ≤ 50)]) (by positivity)
    _ = _ := by unfold jetCost; field_simp; ring

private theorem implicit_difference {b n n₀ p p₀ f f₀ E : ℝ}
    (hb : |b| ≤ 1) (hn : 1/2 ≤ n) (hn₀ : n₀ ≠ 0) (hf : |f₀| ≤ A)
    (now : f = b + (b-p)/n) (old : (b-p₀)/n₀ = f₀-b)
    (hp : |p-p₀| ≤ E) (hΔ : |n-n₀| ≤ E) :
    |f-f₀| ≤ 2*(A+2)*E := by
  have pos : 0 < n := by linarith only [hn]
  have e₁ : (f-b)*n = b-p := (eq_div_iff pos.ne').mp (by rw [now,add_sub_cancel_left])
  have e₀ := (div_eq_iff hn₀).mp old
  have eq : (f-f₀)*n = (p₀-p) + (f₀-b)*(n₀-n) := by linarith only [e₁,e₀]
  have a : |f₀-b| ≤ A+1 := (abs_sub _ _).trans (add_le_add hf hb)
  have bound := abs_add_le (p₀-p) ((f₀-b)*(n₀-n))
  rw [← eq,abs_mul,abs_of_pos pos,abs_mul,abs_sub_comm p₀,abs_sub_comm n₀] at bound
  have hmul := mul_le_mul a hΔ (abs_nonneg _) ((abs_nonneg _).trans a)
  linarith only [bound,hp,hmul,mul_le_mul_of_nonneg_left hn (abs_nonneg (f-f₀))]

private theorem label_small (i : Index) : |label (Cartesian.e i)| ≤ 1 := by
  cases i with
  | none => change |label Divergence.dt| ≤ _; simp
  | some j =>
    cases j using Fin.cases with
    | zero => change |label db| ≤ _; simp
    | succ j => change |label (PressureRows.dy j)| ≤ _; simp

theorem Window.improved (w : Window q y t₀ t ε (rowCost e A))
    (h : Cylinder q y N A ε t₀) (hN : 1 ≤ N) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hA : 0 ≤ A) (row : q.e = e.scaled ε)
    (entry : Smooth q (atLabel t₀ y))
    (first : ∀ i : Index, |D (Cartesian.e i) q.Φ (atLabel t₀ y)| ≤ A)
    (ht : t ∈ spanTime t₀ ε) :
    let c := collarChart q y t₀ ε
    let z := atLabel t y
    let z₀ := atLabel t₀ y
    let C := rowCost e A
    |c.Φ z-q.Φ z₀| ≤ 12*C*ε^41 ∧
    (∀ i : Index, |q.e.ℓ (D (Cartesian.e i) q.u (c.graph z))-
      q.e.ℓ (D (Cartesian.e i) q.u (q.graph z₀))| ≤ jetCost C*ε^24) ∧
    (∀ i : Index, |D (Cartesian.e i) c.Φ z-D (Cartesian.e i) q.Φ z₀| ≤ driftCost A C*ε^24) ∧
    dist (c.args z) (q.args z₀) ≤ driftCost A C*ε^24 := by
  let c := collarChart q y t₀ ε
  let z := atLabel t y
  let z₀ := atLabel t₀ y
  let C := rowCost e A
  have hC : 0 ≤ C := hA.trans (rowCost_ge e hA)
  have inv := w.inverse h ht
  have hx : c.Φ z ∈ cross (center q y t₀) ε := Ioo_subset_Icc_self inv.inside
  have move := w.movement h ht hx inv.level
  have sharp := sharpen he he₁ hC move
  have pressure (i : Index) : |q.e.ℓ (D (Cartesian.e i) q.u (c.graph z))-
      q.e.ℓ (D (Cartesian.e i) q.u (q.graph z₀))| ≤ jetCost C*ε^24 :=
    (h.pressure_word hN he hA row ht hx i).trans sharp
  have hn : 1/2 ≤ pressureX q.e.ℓ (jetAt q.u (c.graph z)) := w.slope _ hx
  have hn₀ : q.normalLabel (q.graph z₀) ≠ 0 := by
    rw [q.normalLabel_inv entry.valid]
    exact inv_ne_zero entry.valid.positive.ne'
  have hu := (h t ht _ hx).1.differentiableAt (by simp)
  have hp : 0 < pressureX q.e.ℓ (jetAt q.u (c.graph z)) := by linarith only [hn]
  have drift (i : Index) :
      |D (Cartesian.e i) c.Φ z-D (Cartesian.e i) q.Φ z₀| ≤ driftCost A C*ε^24 := by
    have now : D (Cartesian.e i) c.Φ (forward q.u q.e.ℓ (offset q y t₀) (c.graph z)) =
        label (Cartesian.e i) + (label (Cartesian.e i) -
          q.e.ℓ (D (Cartesian.e i) q.u (c.graph z))) / pressureX q.e.ℓ (jetAt q.u (c.graph z)) :=
      inv.inverse.derivative hu hp.ne' _
    have anchor : forward q.u q.e.ℓ (offset q y t₀) (c.graph z) = z := inv.anchor
    rw [anchor] at now
    have old := q.graphSlope_eq entry.valid (Cartesian.e i)
    rw [Chart.graphSlope] at old
    rw [driftCost,mul_assoc]
    exact implicit_difference (label_small i) hn hn₀ (first i) now old (pressure i)
      (pressure (some 0))
  refine ⟨move,pressure,drift,?_⟩
  change dist (c.args z) (q.args z₀) ≤ driftCost A C*ε^24
  rw [Prod.dist_eq,max_le_iff]
  have price := mul_le_mul_of_nonneg_right (jetCost_le hA hC) (pow_nonneg he.le 24)
  refine ⟨?_,?_⟩
  · rw [dist_eq_norm]
    have hcost : A/ε^8 ≤ C/ε^17 := div_le_div₀ hC (rowCost_ge e hA)
      (by positivity) (pow_le_pow_of_le_one he.le he₁ (by decide))
    exact (h.first he hA ht hx).trans ((mul_le_mul_of_nonneg_right hcost
      (by positivity)).trans (sharp.trans price))
  · have pos := (mul_nonneg (jetCost_nonneg hC) (pow_nonneg he.le 24)).trans price
    rw [dist_eq_norm,pi_norm_le_iff_of_nonneg pos]
    intro i
    rw [Real.norm_eq_abs]
    exact drift (some i.succ)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Window.improved
