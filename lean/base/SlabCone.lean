import CartesianSystem

/-!
# Local comparison on a fixed Cartesian slab

For times in the interval [0,b], the shrinking cell with initial half-width
a + ν b contains the fixed cell of half-width a. The speed ν depends only on
the principal states. We can therefore fix the larger cell before estimating
any derivatives on it.
-/
namespace Cusp.Cartesian
open Set MeasureTheory SimpleWave Strip Entry

variable {n K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {dir : Fin (n+1) → Index n} {C : Fin (n+1) → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {F : Fin (n+1) → E → LocalEnergy.Form E}
  {R : ℝ}

set_option maxHeartbeats 1500000 in
/-- Compare two smooth solutions on a fixed cell. The derivative bound L
is required only in the larger slab and can be chosen after its width A. -/
theorem slab_cone (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    (b : ℝ) (hb : 0 ≤ b) (a : ℝ) (ha : 0 < a)
    (s : Reg.System e none dir C B F K N)
    (normal : ∀ j, spatial n (Pi.single j 1) = e (dir j)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℝ) (hL : 0 ≤ L), ∃ G : ℝ, 0 < G ∧
    ∀ U V : Space n → E,
      (∀ i, Function.Periodic U ((axes hr period hp).period i)) →
      (∀ i, Function.Periodic V ((axes hr period hp).period i)) →
      (∀ x, time n x ∈ Icc 0 b → |longitudinal n x| ≤ A →
        ({s with L := L, nonneg := hL} : Reg.System e none dir C B F K N).At U V x) →
      ∀ t ∈ Icc 0 b,
        Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n) U V t ≤
          G * Reg.mass e none N (lower A) (upper A period) (Axes.origin e none) (spatial n) U V 0 := by
  obtain ⟨ν,hν,speed⟩ := s.speed_exists 0
  let A := a + ν*b
  have hA : 0 < A := add_pos_of_pos_of_nonneg ha (mul_nonneg hν.le hb)
  have widths (i) : lower A i < upper A period i := by
    cases i using Fin.cases with
    | zero => exact neg_lt_self hA
    | succ i => exact hp i
  let d : Reg.Cone (lower A) (upper A period) e none dir (Axes.origin e none)
      (spatial n) 0 0 b := {
    cell := ⟨widths,normal,fun τ => by
      simpa only [Axes.origin,one_smul] using (hasDerivAt_id' τ).smul_const (e (n := n) none)⟩
    π := longitudinal n
    ρ := time n
    space := by intro τ z; simp [longitudinal,Axes.origin,e]
    clock := by intro τ z; simp [time,Axes.origin,e]
    pt := by simp [longitudinal,e]
    rt := by simp [time,e]
    ν := ν
    nonneg := hν.le
    times := hb
    wide := by
      change -A + ν*(b-0) < A - ν*(b-0)
      unfold A
      linarith }
  refine ⟨A,hA,?_⟩
  intro L hL
  let w : Reg.System e none dir C B F K N := {s with L := L, nonneg := hL}
  obtain ⟨G,hG,estimate⟩ := w.cone_conditional d
  refine ⟨G,hG,?_⟩
  intro U V pu pv good t ht
  have inside (τ) (hτ : τ ∈ Icc 0 t) (z) (hz : z ∈ Icc (d.left τ) (d.right τ)) :
      w.At U V (Axes.origin e none τ + spatial n z) := by
    apply good
    · change d.ρ _ ∈ Icc 0 b
      rw [d.clock]
      exact ⟨hτ.1,hτ.2.trans ht.2⟩
    · change |d.π _| ≤ A
      rw [d.space,abs_le]
      exact ⟨(d.outer hτ.1).1 0 |>.trans (hz.1 0), (hz.2 0).trans ((d.outer hτ.1).2 0)⟩
  have same (i) (hi : i ≠ (axes hr period hp).k) :
      upper A period i - lower A i = upper R period i - lower R i := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => rfl
  have bound := estimate U V t ht inside
    (fun τ hτ z hz => speed _ (inside τ hτ z hz).here)
    (Reg.transverse_of_period (axes hr period hp) _ _ 0 b same pu pv)
  rw [d.start_mass] at bound
  refine le_trans ?_ bound
  have subset : Icc (lower a) (upper a period) ⊆ Icc (d.left t) (d.right t) := by
    have prod := mul_le_mul_of_nonneg_left ht.2 hν.le
    have hl : d.left t ≤ lower a := by
      intro i
      cases i using Fin.cases with
      | zero =>
        change -A + ν*(t-0) ≤ -a
        unfold A
        linarith only [prod]
      | succ i => simp [Reg.Cone.left,lower]
    have hu : upper a period ≤ d.right t := by
      intro i
      cases i using Fin.cases with
      | zero =>
        change a ≤ A - ν*(t-0)
        unfold A
        linarith only [prod]
      | succ i => simp [Reg.Cone.right,upper]
    exact Icc_subset_Icc hl hu
  have init := good 0 (by rw [map_zero]; exact left_mem_Icc.mpr hb)
    (by rw [map_zero,abs_zero]; exact hA.le)
  let f := fun z => spatialDensity e none N U V (Axes.origin e none t + spatial n z)
  have cont : Continuous f := (Reg.spatial_cont e none N init.hu init.hv).comp
    (continuous_const.add (spatial n).continuous)
  unfold Reg.Cone.movingMass Reg.mass Cell.cellVolume
  rw [integral_subtype_comap measurableSet_Icc f,integral_subtype_comap measurableSet_Icc f]
  exact setIntegral_mono_set cont.integrableOn_Icc
    (ae_of_all _ (fun z => spatialDensity_nonneg e none N U V
      (Axes.origin e none t + spatial n z))) subset.eventuallyLE

end Cusp.Cartesian
