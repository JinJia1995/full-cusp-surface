import MHDFourCusp.TiltedCollarDrift
import MHDFourCusp.TiltedCollarRough
import MHDFourCusp.ScaleSelection

/-!
# From a physical cylinder to the high-order collar samples

The constants and threshold precede the choice of the ray, time,
field and chart. The inversion and all first-order estimates use only
the words through order two. Higher physical bounds are passed unchanged
to the independent high-order transfer theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel)
open PressureRows (Chart Eigen Args D forward jetAt pressureX)
open scoped ContDiff

variable {q : Chart} {e : Eigen} {y : Strip.Point 2} {N : ℕ}
  {A ε t₀ t κ C : ℝ} {K : Set Args}

/-- Certify the field equation and eigenpair on the *constructed* chart. -/
theorem Window.regular (w : Window q y t₀ t ε C) (h : Cylinder q y N A ε t₀)
    (he : 0 < ε) (row : q.e = e.scaled ε) (ht : t ∈ spanTime t₀ ε)
    (spec : ∀ v ∈ K, e.Regular v ∧ ContDiffAt ℝ ∞ e.speed v ∧ ContDiffAt ℝ ∞ e.vector v)
    (room : (collarChart q y t₀ ε).args (atLabel t y) ∈ K) :
    Smooth (collarChart q y t₀ ε) (atLabel t y) := by
  let c := collarChart q y t₀ ε
  let z := atLabel t y
  let p := c.graph z
  have inv := w.inverse h ht
  have hx : c.Φ z ∈ cross (center q y t₀) ε := Ioo_subset_Icc_self inv.inside
  have hp : 0 < pressureX q.e.ℓ (jetAt q.u p) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (w.slope _ hx)
  obtain ⟨smooth,solves,_⟩ := h t ht _ hx
  obtain ⟨reg,speed,vector⟩ := spec _ room
  have anchor : forward q.u q.e.ℓ (offset q y t₀) p = z := inv.anchor
  have eq : c.args (forward q.u q.e.ℓ (offset q y t₀) p) =
      PressureRows.input q.e.ℓ (jetAt q.u p) :=
    inv.inverse.args_eq (smooth.differentiableAt (by simp)) hp.ne'
  rw [anchor] at eq
  have eig : q.e.Regular (PressureRows.input q.e.ℓ (jetAt q.u p)) := by
    rw [← eq,row]
    exact reg.scale he.ne'
  have valid : c.Valid (forward q.u q.e.ℓ (offset q y t₀) p) :=
    inv.inverse.valid (smooth.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
      solves hp eig
  rw [anchor] at valid
  refine ⟨valid,smooth,inv.graph,?_,?_⟩
  · change ContDiffAt ℝ ∞ q.e.speed (c.args z)
    rw [row]
    exact speed
  · change ContDiffAt ℝ ∞ q.e.vector (c.args z)
    rw [row]
    exact contDiffAt_const.smul vector

theorem sample_threshold (e : Eigen) (hK : Metric.closedBall (MHD.rest,0) κ ⊆ K)
    (spec : ∀ v ∈ K, e.Regular v ∧ ContDiffAt ℝ ∞ e.speed v ∧ ContDiffAt ℝ ∞ e.vector v)
    (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ B ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (N : ℕ), 1 ≤ N →
      ∀ (q : Chart) (y : Strip.Point 2) (t₀ : ℝ),
        q.e = e.scaled ε → Smooth q (atLabel t₀ y) → q.J (atLabel t₀ y) ≤ 1 →
        (∀ i : Index, |D (Cartesian.e i) q.Φ (atLabel t₀ y)| ≤ A) →
        dist (q.args (atLabel t₀ y)) (MHD.rest,0) ≤ κ/2 → Cylinder q y N A ε t₀ →
        ∃ c : Chart, c.e = q.e ∧ c.u = q.u ∧ c.Φ (atLabel t₀ y) = q.Φ (atLabel t₀ y) ∧
          ∀ t ∈ spanTime t₀ ε, Sample e K N B ε c (atLabel t y) ∧
            |c.Φ (atLabel t y)-q.Φ (atLabel t₀ y)| ≤ B*ε^41 ∧
            (∀ i : Index, |D (Cartesian.e i) c.Φ (atLabel t y)-
              D (Cartesian.e i) q.Φ (atLabel t₀ y)| ≤ B*ε^24) ∧
            dist (c.args (atLabel t y)) (q.args (atLabel t₀ y)) ≤ B*ε^24 := by
  let C := rowCost e A
  let B := max (A+1) (max (12*C) (driftCost A C))
  have hA₁ : A+1 ≤ B := le_max_left _ _
  have hpos : 12*C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hcost : driftCost A C ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have small : ∀ᶠ ε : ℝ in 𝓝 0, 7*C*ε < 1/2 :=
    (show ContinuousAt (fun s : ℝ => 7*C*s) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have budget : ∀ᶠ ε : ℝ in 𝓝 0, driftCost A C*ε^24 < min (κ/2) 1 :=
    (show ContinuousAt (fun s : ℝ => driftCost A C*s^24) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using lt_min (half_pos hκ) zero_lt_one)
  refine ⟨B,by linarith only [hA,hA₁],?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds small,
    eventually_nhdsWithin_of_eventually_nhds budget,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with ε he hs hb he₁
  change 0 < ε at he
  change ε < 1 at he₁
  intro N hN q y t₀ row entry cap first args cyl
  let c := collarChart q y t₀ ε
  have windows := fun t ht => cyl.window hN he he₁.le hA row entry cap hs (t := t) ht
  refine ⟨c,rfl,rfl,(windows t₀ (start_mem _ _)).start cyl,?_⟩
  intro t ht
  have w := windows t ht
  obtain ⟨move,_,deriv,dist'⟩ := w.improved cyl hN he he₁.le hA row entry first ht
  have room : c.args (atLabel t y) ∈ K := by
    apply hK
    rw [Metric.mem_closedBall]
    refine (dist_triangle _ (q.args (atLabel t₀ y)) _).trans ?_
    exact (add_le_add (dist'.trans (lt_min_iff.mp hb).1.le) args).trans_eq (add_halves κ)
  have bound := mul_le_mul_of_nonneg_right hcost (pow_nonneg he.le 24)
  refine ⟨⟨⟨he,he₁.le⟩,row,w.regular cyl he row ht spec room,room,?_,?_⟩,
    move.trans (mul_le_mul_of_nonneg_right hpos (pow_nonneg he.le 41)),
    fun i => (deriv i).trans bound,dist'.trans bound⟩
  · intro i
    have tr := abs_sub_le (D (Cartesian.e i) c.Φ (atLabel t y))
      (D (Cartesian.e i) q.Φ (atLabel t₀ y)) 0
    rw [sub_zero,sub_zero] at tr
    exact tr.trans ((add_le_add ((deriv i).trans (lt_min_iff.mp hb).2.le)
      (first i)).trans (by rw [add_comm]; exact hA₁))
  · intro α ha
    have hx := Ioo_subset_Icc_self (w.inverse cyl ht).inside
    exact ((cyl t ht _ hx).2.2 α ha).trans (div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans hA₁) (by positivity))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.sample_threshold
