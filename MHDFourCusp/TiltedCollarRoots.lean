import MHDFourCusp.TiltedCollarCylinder

/-! The shrinking physical interval has pressure room for one label,
without assuming an already constructed positive post-entry chart. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel)
open PressureRows (Chart Eigen D db)
open PressureRows.Chart (restartRayAt)
open GraphVector.FixedWall (normal value value_deriv)
open scoped ContDiff

variable {q : Chart} {e : Eigen} {y : Strip.Point 2} {N : ℕ} {A ε t₀ t x C : ℝ}

def sliceLevel (q : Chart) (y : Strip.Point 2) (t₀ : ℝ) := q.e.ℓ (q.U (atLabel t₀ y))

/-- Include both signs, so that compactness can propagate them to a
neighborhood in all four variables, including the time endpoints. -/
structure Window (q : Chart) (y : Strip.Point 2) (t₀ t ε C : ℝ) : Prop where
  slope : ∀ x ∈ cross (center q y t₀) ε, 1/2 ≤ normal q.u q.e.ℓ (atLabel t y) x
  left : value q.u q.e.ℓ (atLabel t y) (center q y t₀-ε^18) < sliceLevel q y t₀
  right : sliceLevel q y t₀ < value q.u q.e.ℓ (atLabel t y) (center q y t₀+ε^18)
  residual : |value q.u q.e.ℓ (atLabel t y) (center q y t₀)-sliceLevel q y t₀| ≤ 6*C*ε^41

theorem Cylinder.pressure_diff (h : Cylinder q y N A ε t₀)
    (ht : t ∈ spanTime t₀ ε) (x : ℝ) (hx : x ∈ cross (center q y t₀) ε) :
    HasDerivAt (value q.u q.e.ℓ (atLabel t y)) (normal q.u q.e.ℓ (atLabel t y) x) x :=
  value_deriv ((h t ht x hx).1.differentiableAt (by simp))

theorem Cylinder.pressure_word (h : Cylinder q y N A ε t₀) (hN : 1 ≤ N)
    (he : 0 < ε) (hA : 0 ≤ A) (row : q.e = e.scaled ε) (ht : t ∈ spanTime t₀ ε)
    (hx : x ∈ cross (center q y t₀) ε) (i : Index) :
    |q.e.ℓ (D (Cartesian.e i) q.u (phys y t x))-
      q.e.ℓ (D (Cartesian.e i) q.u (q.graph (atLabel t₀ y)))| ≤
      rowCost e A/ε^17*(|x-center q y t₀|+6*ε^50) :=
  project_drift (m := 16) he hA row (by positivity) (h.second hN he hA ht hx i)

theorem Cylinder.window (h : Cylinder q y N A ε t₀) (hN : 1 ≤ N)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hA : 0 ≤ A) (row : q.e = e.scaled ε)
    (entry : Smooth q (atLabel t₀ y)) (cap : q.J (atLabel t₀ y) ≤ 1)
    (small : 7*rowCost e A*ε < 1/2) (ht : t ∈ spanTime t₀ ε) :
    Window q y t₀ t ε (rowCost e A) := by
  let X := center q y t₀
  let P := value q.u q.e.ℓ (atLabel t y)
  let p := normal q.u q.e.ℓ (atLabel t y)
  let C := rowCost e A
  have hC : 0 ≤ C := hA.trans (rowCost_ge e hA)
  have ha : 1 ≤ q.normalLabel (q.graph (atLabel t₀ y)) := by
    rw [q.normalLabel_inv entry.valid]
    simpa only [inv_one] using (inv_le_inv₀ zero_lt_one entry.valid.positive).mpr cap
  have slope (x : ℝ) (hx : x ∈ cross X ε) : 1/2 ≤ p x := by
    have drift : |p x - q.normalLabel (q.graph (atLabel t₀ y))| ≤ 7*C*ε := by
      refine (h.pressure_word hN he hA row ht hx (some 0)).trans ?_
      calc
        _ ≤ C/ε^17*(7*ε^18) := mul_le_mul_of_nonneg_left (by
          linarith only [cross_iff.mp hx,pow_le_pow_of_le_one he.le he₁ (by decide : 18 ≤ 50)])
            (by positivity)
        _ = _ := by field_simp; ring
    change 7*C*ε < 1/2 at small
    linarith only [(abs_le.mp drift).1,ha,small]
  have error : |P X-sliceLevel q y t₀| ≤ 6*C*ε^41 := by
    have raw := h.first he hA ht (center_mem (center q y t₀) ε)
    rw [sub_self,abs_zero,zero_add] at raw
    refine (project_drift (m := 8) he hA row (by positivity) raw).trans_eq ?_
    change C/ε^(8+1)*(6*ε^50) = _
    field_simp
    ring
  have room : 6*C*ε^41 < ε^18/2 := by
    have c : 6*C*ε^23 < 1/2 := by
      have h' := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one he.le he₁ (by decide : 1 ≤ 23)) (by positivity : 0 ≤ 6*C)
      rw [pow_one] at h'
      change 7*C*ε < 1/2 at small
      linarith only [h',small,mul_nonneg hC he.le]
    linarith only [mul_lt_mul_of_pos_right c (pow_pos he 18)]
  have ab : X-ε^18 < X+ε^18 := by linarith only [pow_pos he 18]
  have diff := h.pressure_diff ht
  have gap (x z : ℝ) (hx : x ∈ cross X ε) (hz : z ∈ cross X ε) (hlt : x < z) :
      (z-x)/2 ≤ P z - P x := by
    obtain ⟨w,hw,hw'⟩ := FromGraph.branch_secant diff hx hz hlt
    change P z-P x = p w*(z-x) at hw'
    linarith only [hw',mul_le_mul_of_nonneg_right (slope w hw) (sub_nonneg.mpr hlt.le)]
  refine ⟨slope,?_,?_,error⟩
  · change P (X-ε^18) < sliceLevel q y t₀
    have lower := gap _ X (left_mem_Icc.mpr ab.le) (center_mem X ε) (sub_lt_self _ (by positivity))
    linarith only [lower,room,(abs_le.mp error).2]
  · change sliceLevel q y t₀ < P (X+ε^18)
    have upper := gap X _ (center_mem X ε) (right_mem_Icc.mpr ab.le)
      (lt_add_of_pos_right _ (by positivity))
    linarith only [upper,room,(abs_le.mp error).1]

theorem Window.unique (w : Window q y t₀ t ε C) (h : Cylinder q y N A ε t₀)
    (ht : t ∈ spanTime t₀ ε) :
    ∃! x, x ∈ Ioo (center q y t₀-ε^18) (center q y t₀+ε^18) ∧
      q.e.ℓ (q.u (phys y t x)) = sliceLevel q y t₀ := by
  have width : center q y t₀-ε^18 ≤ center q y t₀+ε^18 :=
    by linarith only [show 0 ≤ ε^18 by positivity]
  obtain ⟨x,hx,he,hu⟩ := FromGraph.branch_root width (h.pressure_diff ht)
    (fun z hz => lt_of_lt_of_le (by norm_num) (w.slope z hz)) w.left w.right
  exact ⟨x,⟨hx,he⟩,fun z hz => hu z (Ioo_subset_Icc_self hz.1) hz.2⟩

theorem Window.movement (w : Window q y t₀ t ε C) (h : Cylinder q y N A ε t₀)
    (ht : t ∈ spanTime t₀ ε) (hx : x ∈ cross (center q y t₀) ε)
    (level : q.e.ℓ (q.u (phys y t x)) = sliceLevel q y t₀) :
    |x-center q y t₀| ≤ 12*C*ε^41 := by
  have lower := FromGraph.branch_lower (h.pressure_diff ht) w.slope
    (center_mem _ _) hx
  change value q.u q.e.ℓ (atLabel t y) x = _ at level
  rw [level,abs_sub_comm (center q y t₀)] at lower
  linarith only [lower,w.residual]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Cylinder.window
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Window.unique
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Window.movement
