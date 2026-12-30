import MHDFourCusp.TiltedChartProfileBound
import MHDFourCusp.TiltedChartJetBound

/-!
# Uniform jets after changing the clock

Only positive derivatives of the inner map enter the composition
estimate. In particular the absolute entrance time never occurs in
the cost. At elapsed times of absolute value at most one, the time
coordinate is bounded independently of the size of the spatial label.
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullCover (Angles Slope)
open Divergence (dt)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t₀ ε A d : ℝ} {y : Strip.Point 2} {w : Slope} {n : ℕ} {f : Point → E}

def entranceClock (t₀ ε : ℝ) (ψ : Point → ℝ) (x : Point) : Point :=
  x + (x none * (ε*ψ x)) • dt + t₀ • dt

theorem entranceClock_zero (t₀ ε : ℝ) (ψ : Point → ℝ) (y : Strip.Point 2) :
    entranceClock t₀ ε ψ (atLabel 0 y) = atLabel t₀ y := by
  simp [entranceClock,atLabel,add_comm]

theorem entranceClock_smooth (t₀ ε : ℝ) {ψ : Point → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (entranceClock t₀ ε ψ) :=
  (contDiff_id.add (((Cartesian.time 2).contDiff.mul
    (contDiff_const.mul hψ)).smul contDiff_const)).add contDiff_const

private theorem linear_positive (L : Point →L[ℝ] E) (h : ‖L‖ ≤ 1) (x : Point)
    (j : ℕ) (hj : 1 ≤ j) : ‖iteratedFDeriv ℝ j L x‖ ≤ 1 := by
  cases j with
  | zero => omega
  | succ j =>
    have eq : fderiv ℝ L = fun _ : Point => L := funext fun _ => L.fderiv
    rw [← norm_iteratedFDeriv_fderiv,eq]
    cases j with
    | zero => rwa [norm_iteratedFDeriv_zero]
    | succ j => simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,zero_le_one]

private theorem time_bound (j : ℕ) (y : Strip.Point 2) {s : ℝ} (hs : |s| ≤ 1) :
    ‖iteratedFDeriv ℝ j (Cartesian.time 2) (atLabel s y)‖ ≤ 1 := by
  by_cases hj : j = 0
  · subst j
    rw [norm_iteratedFDeriv_zero]
    simpa [atLabel,Cartesian.time,dt,Cartesian.e,Real.norm_eq_abs] using hs
  refine linear_positive _ ?_ _ _ (by omega)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [one_mul]
  exact norm_le_pi_norm x none

private theorem nat_le_smooth (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (j : ℕ∞)))

private theorem correction_bound (z : Angles) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hw : ‖w‖ ≤ d) (y : Strip.Point 2) {s : ℝ} (hs : |s| ≤ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun x : Point => (x none * (ε*torusProfile z d w x)) • dt)
      (atLabel s y)‖ ≤ 2^j*(6*d) := by
  let ψ := torusProfile z d w
  let x := atLabel s y
  have hψ : ContDiff ℝ ∞ ψ := torusProfile_smooth z d w
  have sm : ContDiff ℝ ∞ (fun v => ε*ψ v) := contDiff_const.mul hψ
  have price (i : ℕ) : ‖iteratedFDeriv ℝ i (fun v => ε*ψ v) x‖ ≤ 6*d := by
    change ‖iteratedFDeriv ℝ i (fun v => ε • ψ v) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hψ.contDiffAt.of_le (nat_le_smooth i))]
    have hε : ‖ε‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg he]
    exact (norm_smul_le ε (iteratedFDeriv ℝ i ψ x)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hε).trans (torusProfile_iterated z hw i x))
  let g := fun v : Point => Cartesian.time 2 v * (ε*ψ v)
  have hg : ContDiff ℝ ∞ g := (Cartesian.time 2).contDiff.mul sm
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight dt
  have hL : ‖L‖ ≤ 1 := by
    have hdt : ‖dt‖ = 1 :=
      (Pi.norm_single (G := fun _ : Index => ℝ) (i := none) 1).trans norm_one
    apply L.opNorm_le_bound zero_le_one
    intro v
    change ‖v • dt‖ ≤ _
    rw [norm_smul,hdt,mul_one,one_mul]
  change ‖iteratedFDeriv ℝ j (L ∘ g) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hg.contDiffAt (nat_le_smooth j)]
  apply (L.norm_compContinuousMultilinearMap_le _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) hL).trans
  refine (norm_iteratedFDeriv_mul_le (Cartesian.time 2).contDiff sm x
    (nat_le_smooth j)).trans ?_
  have sum : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [← sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) (time_bound i y hs))
    (price (j-i)) (norm_nonneg _) (by positivity)

/-- There is no bound on the zeroth derivative of the clock here. -/
theorem torus_clock_positive_on_slice (t₀ : ℝ) (z : Angles) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hw : ‖w‖ ≤ d) (y : Strip.Point 2) {s : ℝ} (hs : |s| ≤ 1) (j : ℕ) (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (entranceClock t₀ ε (torusProfile z d w)) (atLabel s y)‖ ≤
      (2*(1+6*d))^j := by
  have hd := (norm_nonneg _).trans hw
  let x := atLabel s y
  let g := fun v : Point => (v none * (ε*torusProfile z d w v)) • dt
  have hg : ContDiffAt ℝ j g x :=
    ((Cartesian.time 2).contDiff.mul
      (contDiff_const.mul ((torusProfile_smooth z d w).of_le
        (nat_le_smooth j)))).contDiffAt.smul contDiffAt_const
  change ‖iteratedFDeriv ℝ j (fun v => (id v + g v) + t₀ • dt) x‖ ≤ _
  rw [iteratedFDeriv_add_apply' (contDiffAt_id.add hg) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : j ≠ 0),Pi.zero_apply,add_zero,
    iteratedFDeriv_add_apply' contDiffAt_id hg]
  have hid : ‖iteratedFDeriv ℝ j (id : Point → Point) x‖ ≤ 1 :=
    linear_positive (ContinuousLinearMap.id ℝ Point) ContinuousLinearMap.norm_id_le x j hj
  refine (norm_add_le _ _).trans ((add_le_add hid
    (correction_bound z he he₁ hw y hs j)).trans ?_)
  rw [mul_pow]
  calc
    _ ≤ 2^j + 2^j*(6*d) := add_le_add (one_le_pow₀ (by norm_num)) le_rfl
    _ = 2^j*(1+6*d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by linarith only [hd] : 1 ≤ 1+6*d) (by omega)) (by positivity)

theorem torus_clock_positive (t₀ : ℝ) (z : Angles) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hw : ‖w‖ ≤ d) (y : Strip.Point 2) (j : ℕ) (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (entranceClock t₀ ε (torusProfile z d w)) (atLabel 0 y)‖ ≤
      (2*(1+6*d))^j :=
  torus_clock_positive_on_slice t₀ z he he₁ hw y (by norm_num : |(0:ℝ)| ≤ 1) j hj

private theorem word_le_iterated {x : Point} (hf : ContDiffAt ℝ ∞ f x) (β : Word) :
    ‖jet β f x‖ ≤ ‖iteratedFDeriv ℝ β.length f x‖ := by
  induction β generalizing f with
  | nil => rw [List.length_nil,norm_iteratedFDeriv_zero]; exact le_rfl
  | cons i β ih =>
    rw [jet_cons,List.length_cons]
    have h := norm_iteratedFDeriv_clm_apply_const (c := Cartesian.e i)
      (hf.fderiv_right (m := ∞) (by simp)) (nat_le_smooth β.length)
    have hi : ‖Cartesian.e i‖ = 1 :=
      (Pi.norm_single (G := fun _ : Index => ℝ) (i := i) 1).trans norm_one
    rw [norm_iteratedFDeriv_fderiv,hi,one_mul] at h
    exact (ih (step_smooth hf i)).trans h

/-- A local outer map suffices for composition. Only its finite jet at
the image point is charged, with no estimate on a larger open set. -/
theorem clock_comp_jet {F : Point → Point} {x : Point} {D : ℝ}
    (hF : ContDiff ℝ ∞ F) (hf : ContDiffAt ℝ ∞ f (F x)) (hD : 1 ≤ D)
    (bound : ∀ α : Word, α.length ≤ n → ‖jet α f (F x)‖ ≤ A)
    (inner : ∀ j : ℕ, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j F x‖ ≤ D^j)
    (β : Word) (hβ : β.length ≤ n) :
    ‖jet β (f ∘ F) x‖ ≤ n.factorial * (4^n*A) * D^n := by
  have hA := (norm_nonneg _).trans (bound [] (Nat.zero_le _))
  have hD₀ := zero_le_one.trans hD
  let V := _root_.interior {v | ContDiffAt ℝ n f v}
  have op : IsOpen V := isOpen_interior
  have mem : F x ∈ V := mem_interior_iff_mem_nhds.mpr
    ((hf.of_le (nat_le_smooth n)).eventually (by simp))
  have reg : ContDiffOn ℝ n f V := fun v hv =>
    (show ContDiffAt ℝ n f v from interior_subset hv).contDiffWithinAt
  have pre := op.preimage hF.continuous
  have hmem : x ∈ F ⁻¹' V := mem
  have sm : ContDiffOn ℝ n F (F ⁻¹' V) := (hF.of_le (nat_le_smooth n)).contDiffOn
  have deg : (β.length : WithTop ℕ∞) ≤ n := by exact_mod_cast hβ
  have hb := norm_iteratedFDerivWithin_comp_le (C := 4^n*A) (D := D) reg sm deg
    op.uniqueDiffOn pre.uniqueDiffOn (mapsTo_preimage F V) hmem
    (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j op mem]
      apply (iterated_norm_of_cartesian_words hA hf j
        (fun α eq => bound α (eq.trans_le (hj.trans hβ)))).trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hj.trans hβ)) hA)
    (fun j hj hj' => by
      rw [iteratedFDerivWithin_of_isOpen j pre hmem]
      exact inner j hj (hj'.trans hβ))
  rw [iteratedFDerivWithin_of_isOpen β.length pre hmem] at hb
  apply (word_le_iterated (hf.comp x hF.contDiffAt) β).trans
  exact hb.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hβ)) (by positivity))
    (pow_le_pow_right₀ hD hβ) (by positivity) (by positivity))

def clockJetCost (n : ℕ) (A d : ℝ) : ℝ :=
  n.factorial * (4^n*A) * (2*(1+6*d))^n

theorem torus_clock_jet (z : Angles) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hw : ‖w‖ ≤ d)
    (hf : ContDiffAt ℝ ∞ f (atLabel t₀ y))
    (bound : ∀ α : Word, α.length ≤ n → ‖jet α f (atLabel t₀ y)‖ ≤ A)
    (β : Word) (hβ : β.length ≤ n) :
    ‖jet β (f ∘ entranceClock t₀ ε (torusProfile z d w)) (atLabel 0 y)‖ ≤
      clockJetCost n A d := by
  have hd := (norm_nonneg _).trans hw
  refine clock_comp_jet (D := 2*(1+6*d))
    (entranceClock_smooth _ _ (torusProfile_smooth z d w)) ?_ (by linarith only [hd]) ?_
    (fun j hj _ => torus_clock_positive t₀ z he he₁ hw y j hj) β hβ
  · rwa [entranceClock_zero]
  · rwa [entranceClock_zero]

/-- The flat clock is a pure translation; it has no derivative loss. -/
theorem flat_clock_jet (f : Point → E) (t₀ ε : ℝ) (y : Strip.Point 2) (β : Word) :
    jet β (f ∘ entranceClock t₀ ε 0) (atLabel 0 y) = jet β f (atLabel t₀ y) := by
  have shift (i : Index) (h : Point → E) :
      step i (h ∘ entranceClock t₀ ε 0) = step i h ∘ entranceClock t₀ ε 0 := by
    funext x
    simp only [step,Chain.directional,Function.comp_def,entranceClock,Pi.zero_apply,
      mul_zero,zero_smul,add_zero,fderiv_comp_add_right]
  induction β generalizing f with
  | nil => change f (entranceClock t₀ ε 0 (atLabel 0 y)) = _; rw [entranceClock_zero]; rfl
  | cons i β ih => rw [jet_cons,jet_cons,shift,ih]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.torus_clock_jet
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.flat_clock_jet
