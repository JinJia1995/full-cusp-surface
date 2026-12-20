import FullCuspTube

/-!
# Uniform Taylor bounds along the label lines

The first derivatives of the remainders have already lost a power
of distance to the moving center. The mean value bound on the segment
between the two labels recovers this power. This gives one constant
for the position, the spacing and the vector state.
-/
namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian FullLeaves Chain SimpleWave StripNorm TerminalUpgrade
open scoped Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : g.Geometry) {h : g.Covered}
  {y : Y 2} {t D a b : ℝ}


private theorem step {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ → F} {r : ℝ} {j : ℕ}
    (ha : a ∈ Icc (-r) r) (hb : b ∈ Icc (-r) r) (hD : 0 < D)
    (zero : p b = 0)
    (estimate : ∀ z ∈ Icc (-r) r, ∃ v : F, HasDerivAt p v z ∧ ‖v‖ ≤ D*|z-b|^j) :
    ‖p a‖ ≤ D*|a-b|^(j+1) := by
  let I := Icc (min a b) (max a b)
  have sub : I ⊆ Icc (-r) r := Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
  have dist (z : ℝ) (hz : z ∈ I) : |z-b| ≤ |a-b| := by
    rcases le_total a b with h|h
    · rw [show I = Icc a b by simp [I,h]] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hz.1]
    · rw [show I = Icc b a by simp [I,h]] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hz.2]
  have lim (z : ℝ) (hz : z ∈ I) : ‖deriv p z‖ ≤ D*|a-b|^j := by
    obtain ⟨v,dv,hv⟩ := estimate z (sub hz)
    rw [dv.deriv]
    exact hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (dist z hz) j) hD.le)
  have v := (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_deriv_le
    (f := p) (fun z hz => (estimate z (sub hz)).choose_spec.1.differentiableAt) lim
    (show b ∈ I from ⟨min_le_right _ _, le_max_right _ _⟩)
    (show a ∈ I from ⟨min_le_left _ _,le_max_left _ _⟩)
  rw [zero,sub_zero,Real.norm_eq_abs,mul_assoc,← pow_succ] at v
  exact v

theorem high_lip (bound : G.TaylorBound D) (_hD : 0 < D) (ht : t ∈ last h y)
    (ha : a ∈ Icc (-G.r) G.r) (hb : b ∈ Icc (-G.r) G.r) :
    |pos h 3 t y a - pos h 3 t y b| ≤ D*|a-b| ∧
    ‖state h 1 t y a - state h 1 t y b‖ ≤ D*|a-b| := by
  constructor
  · have bd (z : ℝ) (hz : z ∈ Icc (-G.r) G.r) : ‖deriv (pos h 3 t y) z‖ ≤ D := by
      rw [(axial_p h 3 (by decide) y t ht z (G.restrict hz)).deriv,
        Real.norm_eq_abs,G.spacing_formula ht hz]
      exact (bound _ _ _ _).1
    have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (axial_p h 3 (by decide) y t ht z (G.restrict hz)).differentiableAt) bd hb ha
    rwa [Real.norm_eq_abs,Real.norm_eq_abs] at he
  · have bd (z : ℝ) (hz : z ∈ Icc (-G.r) G.r) : ‖deriv (state h 1 t y) z‖ ≤ D := by
      rw [(axial_q h 1 (by decide) y t ht z (G.restrict hz)).deriv,
        state_eq h _ _ _ (early h y t ht) z (Ioo_subset_Icc_self (G.restrict hz))]
      exact (bound _ _ _ _).2
    have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (axial_q h 1 (by decide) y t ht z (G.restrict hz)).differentiableAt) bd hb ha
    rwa [Real.norm_eq_abs] at he

theorem stationary (ht : t ∈ last h y) : pos h 2 t y (G.A h y t) = 0 :=
  (G.spacing_formula ht (G.closed_label ht) 2).trans
    ((G.strip (pick h y)).stationary (y := y) (early h y t ht))


theorem taylor (bound : G.TaylorBound D) (hD : 0 < D)
    (ht : t ∈ last h y) (ha : a ∈ Icc (-G.r) G.r) :
    let A := G.A h y t
    let z := a-A
    let m := pos h 1 t y A
    let B := pos h 3 t y A / 6
    |pos h 0 t y a - G.X h y t - (m*z+B*z^3)| ≤ D*|z|^4 ∧
    |pos h 1 t y a - (m+3*B*z^2)| ≤ D*|z|^3 ∧
    ‖state h 0 t y a - state h 0 t y A - z • state h 1 t y A‖ ≤ D*|z|^2 := by
  intro A z m B
  have hA : A ∈ Icc (-G.r) G.r := G.closed_label ht
  let p := fun j => pos h j t y
  have d (j : ℕ) (hj : j < 4) (v : ℝ) (hv : v ∈ Icc (-G.r) G.r) :
      HasDerivAt (p j) (p (j+1) v) v :=
    axial_p h j hj y t ht v (G.restrict hv)
  have drift (x : ℝ) (hx : x ∈ Icc (-G.r) G.r) :
      |p 2 x - p 3 A*(x-A)| ≤ D*|x-A|^2 := by
    refine step (p := fun v => p 2 v - p 3 A*(v-A)) (j := 1) hx hA hD ?_ ?_
    · simp [p,A,G.stationary ht]
    intro v hv
    have hv' := (d 2 (by decide) v hv).sub (((hasDerivAt_id' v).sub_const A).const_mul (p 3 A))
    rw [mul_one] at hv'
    exact ⟨_,hv',by rw [Real.norm_eq_abs,pow_one]; exact (G.high_lip bound hD ht hv hA).1⟩
  have spacing (x : ℝ) (hx : x ∈ Icc (-G.r) G.r) :
      |p 1 x - (m+3*B*(x-A)^2)| ≤ D*|x-A|^3 := by
    refine step (p := fun v => p 1 v - (m+3*B*(v-A)^2)) (j := 2) hx hA hD ?_ ?_
    · simp [p,m]
    intro v hv
    have hv' := (d 1 (by decide) v hv).sub
      (((((hasDerivAt_id' v).sub_const A).pow 2).const_mul (3*B)).const_add m)
    refine ⟨_,hv',?_⟩
    rw [Real.norm_eq_abs]
    convert drift v hv using 3
    unfold B p
    norm_num
    ring
  refine ⟨?_,spacing a ha,?_⟩
  · refine step (p := fun v => p 0 v - G.X h y t - (m*(v-A)+B*(v-A)^3))
      (j := 3) ha hA hD ?_ ?_
    · simp [p,A,X]
    intro v hv
    have line := (hasDerivAt_id' v).sub_const A
    have hv' := ((d 0 (by decide) v hv).sub_const (G.X h y t)).sub
      ((line.const_mul m).add ((line.pow 3).const_mul B))
    refine ⟨_,hv',?_⟩
    rw [Real.norm_eq_abs]
    convert spacing v hv using 3
    norm_num
    ring
  · refine step (p := fun v => state h 0 t y v - state h 0 t y A - (v-A) • state h 1 t y A)
      (j := 1) ha hA hD ?_ ?_
    · simp
    intro v hv
    have hv' := ((axial_q h 0 (by decide) y t ht v (G.restrict hv)).sub_const (state h 0 t y A)).sub
      (((hasDerivAt_id' v).sub_const A).smul_const (state h 1 t y A))
    rw [one_smul] at hv'
    exact ⟨_,hv',by rw [pow_one]; exact (G.high_lip bound hD ht hv hA).2⟩

end
end Cusp.FullAtlas.Cuts.Geometry

#print axioms Cusp.FullAtlas.Cuts.Geometry.taylor


