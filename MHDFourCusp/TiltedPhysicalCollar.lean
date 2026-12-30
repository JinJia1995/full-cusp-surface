import MHDFourCusp.CollarChartAmplitude
import MHDFourCusp.RestartRootLocal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Quantitative collar inversion in the actual Cartesian solution.
The metric for this argument is the fixed physical collar width,
not the minimum spacing at a core label. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section

namespace MHDFourCusp.MHD.PressureRows.Chart
open Cusp Set
open Divergence (Point Field dt)
open scoped ContDiff

/-- A Cartesian bound supplies a collar spacing floor directly, without
a bound on the spacing derivative or an application of the core energy. -/
theorem spacing_floor_of_physical_normal
    (q : Chart) (p : Point) (h : q.Valid p) {C : ℝ}
    (hC : 0 < C) (hU : q.normalLabel (q.graph p) ≤ C) :
    1/C ≤ q.J p := by
  have h' := hU
  rw [normalLabel_inv h, ← one_div] at h'
  have hm := (div_le_iff₀ h.positive).mp h'
  exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hm)

theorem spacing_floor_of_normalized_jet
    (q : Chart) (p : Point) (h : q.Valid p) {ε M : ℝ} {e : Eigen}
    (he : q.e = e.scaled ε)
    (hM : ‖D db (normalizedState ε q.u) (q.graph p)‖ ≤ M) :
    1/(1 + ‖e.ℓ‖*M) ≤ q.J p := by
  have hM0 := (norm_nonneg _).trans hM
  apply spacing_floor_of_physical_normal q p h
  · positivity
  rw [normalLabel_scaled he (h.solution.differentiableAt (by decide))]
  exact (le_abs_self _).trans <|
    (e.ℓ.le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_left hM (norm_nonneg _)).trans (by linarith only)

open PressureWord (Word jet step jet_cons jet_linear jet_add jet_zero)

/-- The constant rest offset disappears from a positive Cartesian
word. Consequently the scaled pressure row does not cost an inverse
amplitude in the physical collar derivative bounds. -/
theorem scaled_pressure_word (u : Field) (e : Eigen) (ε : ℝ) (p : Point)
    (h : ContDiffAt ℝ ∞ u p) (α : Word) (ha : α ≠ []) :
    PressureWord.jet α (fun y => (e.scaled ε).ℓ (u y)) p =
      e.ℓ (PressureWord.jet α (normalizedState ε u) p) := by
  let v := normalizedState ε u
  have hv : ContDiffAt ℝ ∞ v p := (h.sub contDiffAt_const).const_smul ε⁻¹
  let c := ε⁻¹ * e.ℓ rest
  have he : (fun y => (e.scaled ε).ℓ (u y)) = fun y => e.ℓ (v y)+c := by
    funext y
    change ε⁻¹ * e.ℓ (u y) = e.ℓ (ε⁻¹ • (u y-rest)) + ε⁻¹ * e.ℓ rest
    rw [map_smul,smul_eq_mul,map_sub]
    ring
  have hL : ContDiffAt ℝ ∞ (fun y => e.ℓ (v y)) p :=
    e.ℓ.contDiff.contDiffAt.comp p hv
  have hconst : ContDiffAt ℝ ∞ (fun _ : Point => c) p := contDiffAt_const
  rw [he, jet_add hL hconst, jet_linear hv e.ℓ]
  have hc : PressureWord.jet α (fun _ : Point => c) p = 0 := by
    cases α with
    | nil => exact (ha rfl).elim
    | cons j β =>
      have hh : step j (fun _ : Point => c) = fun _ => 0 := by
        funext y
        simp [step,Chain.directional]
      rw [jet_cons, hh, jet_zero]
  rw [hc,add_zero]

/-- Convert the already regular entrance geometry to the
Cartesian margins used for collar inversion. The sign follows from
the pressure gauge, not from a collar evolution argument. -/
theorem collar_entrance_pressure_margins
    (q : Chart) (p : Point) (h : q.Valid p) (j₀ j₁ κ γ : ℝ)
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (hJ₀ : j₀ ≤ q.J p) (hJ₁ : q.J p ≤ j₁)
    (hroom : 2*γ*j₁ ≤ 1) (hK : ‖fun i => q.K i p‖ ≤ j₀*(κ*γ/2)) :
    let v := jetAt q.u (q.graph p)
    (2*γ ≤ pressureX q.e.ℓ v) ∧ ‖pressureY q.e.ℓ v‖ ≤ κ*γ/2 := by
  let v := jetAt q.u (q.graph p)
  have hx : pressureX q.e.ℓ v = (q.J p)⁻¹ := normalLabel_inv h
  have hf : 0 ≤ κ*γ/2 := div_nonneg (mul_nonneg hκ hγ) (by norm_num)
  constructor
  · rw [hx, ← one_div]
    exact (le_div_iff₀ h.positive).mpr
      ((mul_le_mul_of_nonneg_left hJ₁ (mul_nonneg (by norm_num) hγ)).trans hroom)
  · rw [pi_norm_le_iff_of_nonneg hf]
    intro i
    have hY := graphSlope_eq h (dy i)
    rw [graphSlope, label_y, zero_sub, sub_zero, normalLabel_inv h] at hY
    change (-pressureY q.e.ℓ v i) / (q.J p)⁻¹ = q.K i p at hY
    have hY' := (div_eq_iff (inv_ne_zero h.positive.ne')).mp hY
    have hy : pressureY q.e.ℓ v i = -(q.K i p * (q.J p)⁻¹) := by linarith only [hY']
    rw [hy,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (inv_pos.mpr h.positive)]
    have hKi : |q.K i p| ≤ q.J p*(κ*γ/2) :=
      ((by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j => q.K j p) i :
        |q.K i p| ≤ ‖fun j => q.K j p‖).trans hK).trans
        (mul_le_mul_of_nonneg_right hJ₀ hf)
    calc
      _ ≤ (q.J p*(κ*γ/2))*(q.J p)⁻¹ :=
        mul_le_mul_of_nonneg_right hKi (inv_nonneg.mpr h.positive.le)
      _ = _ := by rw [mul_comm (q.J p),mul_assoc,mul_inv_cancel₀ h.positive.ne',mul_one]

end MHDFourCusp.MHD.PressureRows.Chart

namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Set Filter Topology MHD MHD.PressureRows MHD.PressureWord
open FullBoundary (Development)
open CartesianEnergy (perturbedProblem)
open Divergence (Field dt)
open PressureRows.Chart (atLong intervalRoot intervalPosition normalizedState)
open PressureEnergy (event Space vec)
open scoped ContDiff

/-- A scalar mean-value comparison on a regular physical segment. -/
private theorem increment_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hD : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hB : ∀ x ∈ Icc a b, |deriv f x| ≤ C) :
    |f b - f a| ≤ C*(b-a) := by
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using
    (convex_Icc (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_deriv_le hD
      (fun x hx => by simpa [Real.norm_eq_abs] using hB x hx)
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

private theorem center_increment {f : ℝ → ℝ} {X r C : ℝ} {x : ℝ}
    (hx : x ∈ Icc (X-r) (X+r))
    (hD : ∀ y ∈ Icc (X-r) (X+r), DifferentiableAt ℝ f y)
    (hB : ∀ y ∈ Icc (X-r) (X+r), |deriv f y| ≤ C) :
    |f x - f X| ≤ C*|x-X| := by
  have hr : 0 ≤ r := by linarith only [hx.1,hx.2]
  have hR : X ≤ X+r := by linarith only [hr]
  have hL : X-r ≤ X := by linarith only [hr]
  rcases le_total X x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact increment_bound h (fun y hy => hD y ⟨hL.trans hy.1,hy.2.trans hx.2⟩)
      (fun y hy => hB y ⟨hL.trans hy.1,hy.2.trans hx.2⟩)
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,abs_sub_comm]
    exact increment_bound h (fun y hy => hD y ⟨hx.1.trans hy.1,hy.2.trans hR⟩)
      (fun y hy => hB y ⟨hx.1.trans hy.1,hy.2.trans hR⟩)

private theorem physical_section_time (z : Space) (s x : ℝ) :
    HasDerivAt (fun t => atLong (event t z) x) dt s := by
  have h : HasDerivAt (fun t => event t z) dt s := by
    simpa only [one_smul] using
      ((hasDerivAt_id' s).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
  have hz (t : ℝ) : label (event t z) = z 0 := by
    change label (t • dt + Cartesian.spatial 2 z) = z 0
    rw [map_add,map_smul,label_t,smul_zero,zero_add] <;> rfl
  simpa only [atLong, hz] using h.add_const ((x-z 0) • db)

private theorem physical_section_normal (z : Point) (x : ℝ) :
    HasDerivAt (atLong z) db x := by
  unfold atLong
  simpa only [one_smul,zero_add] using
    ((hasDerivAt_const x z).add (((hasDerivAt_id x).sub_const (label z)).smul_const db))

/-- A regular Cartesian window propagates values from its entrance
center. The bound is uniform up to the edge of the window. -/
theorem physical_window_drift
    (P : Point → ℝ) (z : Space) (a b X r A B : ℝ)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hDiff : ∀ s ∈ Icc a b, ∀ x ∈ Icc (X-r) (X+r),
      DifferentiableAt ℝ P (atLong (event s z) x))
    (hNormal : ∀ s ∈ Icc a b, ∀ x ∈ Icc (X-r) (X+r),
      |D db P (atLong (event s z) x)| ≤ A)
    (hTime : ∀ s ∈ Icc a b, ∀ x ∈ Icc (X-r) (X+r),
      |D dt P (atLong (event s z) x)| ≤ B) :
    ∀ s ∈ Icc a b, ∀ x ∈ Icc (X-r) (X+r),
      |P (atLong (event s z) x) - P (atLong (event a z) X)| ≤ A*|x-X| + B*(s-a) := by
  have hX : X ∈ Icc (X-r) (X+r) := ⟨by linarith,by linarith⟩
  intro s hs x hx
  have haS (τ : ℝ) (hτ : τ ∈ Icc a s) :
      HasDerivAt (fun t => P (atLong (event t z) X)) (D dt P (atLong (event τ z) X)) τ :=
    (hDiff τ ⟨hτ.1,hτ.2.trans hs.2⟩ X hX).hasFDerivAt.comp_hasDerivAt τ
      (physical_section_time z τ X)
  have ht := increment_bound hs.1 (fun τ hτ => (haS τ hτ).differentiableAt)
    (fun τ hτ => by rw [(haS τ hτ).deriv]; exact hTime τ ⟨hτ.1,hτ.2.trans hs.2⟩ X hX)
  have hxD (ξ : ℝ) (hξ : ξ ∈ Icc (X-r) (X+r)) :
      HasDerivAt (fun y => P (atLong (event s z) y)) (D db P (atLong (event s z) ξ)) ξ :=
    (hDiff s hs ξ hξ).hasFDerivAt.comp_hasDerivAt ξ (physical_section_normal (event s z) ξ)
  have hxd := center_increment hx (fun ξ hξ => (hxD ξ hξ).differentiableAt)
    (fun ξ hξ => by rw [(hxD ξ hξ).deriv]; exact hNormal s hs ξ hξ)
  exact (abs_sub_le _ (P (atLong (event s z) X)) _).trans (add_le_add hxd ht)

/-- A uniform physical interval supplies the bracket for every time
in the trial, without a compactness radius that might shrink with the
core minimum. The input displacement is the ordinary pressure drift
at the fixed entrance center. -/
theorem collar_root_of_drift
    (u : Field) (e : Eigen) (c : ℝ) (z : Point) (X r T γ : ℝ)
    (hr : 0 < r) (hγ : 0 < γ) (hsmall : T < γ*r)
    (hcenter : |e.ℓ (u (atLong z X)) - (label z+c)| ≤ T)
    (hDiff : ∀ x ∈ Icc (X-r) (X+r), DifferentiableAt ℝ u (atLong z x))
    (hPos : ∀ x ∈ Icc (X-r) (X+r),
      γ ≤ D db (fun p => e.ℓ (u p)) (atLong z x)) :
    (∃! x, intervalRoot u e c (fun _ => X-r) (fun _ => X+r) z x) ∧
      ∀ x, intervalRoot u e c (fun _ => X-r) (fun _ => X+r) z x →
        |x-X| ≤ T/γ := by
  let f := fun x => e.ℓ (u (atLong z x))
  have hfd (x : ℝ) (hx : x ∈ Icc (X-r) (X+r)) :
      HasDerivAt f (D db (fun p => e.ℓ (u p)) (atLong z x)) x :=
    (e.ℓ.differentiableAt.comp _ (hDiff x hx)).hasFDerivAt.comp_hasDerivAt x
      (physical_section_normal z x)
  have hc : ContinuousOn f (Icc (X-r) (X+r)) :=
    fun x hx => (hfd x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (fun x => f x-γ*x) (Icc (X-r) (X+r)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.sub
      (continuous_const.mul continuous_id).continuousOn)
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hfd x (Ioo_subset_Icc_self hx)).sub
        ((hasDerivAt_id x).const_mul γ)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    rw [((hfd x (Ioo_subset_Icc_self hx)).sub
      ((hasDerivAt_id x).const_mul γ)).deriv, mul_one]
    exact sub_nonneg.mpr (hPos x (Ioo_subset_Icc_self hx))
  have hLR : X-r ≤ X+r := by linarith
  have hX : X ∈ Icc (X-r) (X+r) := ⟨by linarith,by linarith⟩
  have hL := hmono (left_mem_Icc.mpr hLR) hX hX.1
  have hR := hmono hX (right_mem_Icc.mpr hLR) hX.2
  change |f X - (label z+c)| ≤ T at hcenter
  change f (X-r)-γ*(X-r) ≤ f X-γ*X at hL
  change f X-γ*X ≤ f (X+r)-γ*(X+r) at hR
  constructor
  · exact PressureRows.Chart.intervalRoot_of_positive_derivative
      (by nlinarith only [hL,(abs_le.mp hcenter).2,hsmall])
      (by nlinarith only [hR,(abs_le.mp hcenter).1,hsmall])
      hLR hc (fun x hx => by
        change 0 < deriv f x
        rw [(hfd x (Ioo_subset_Icc_self hx)).deriv]
        exact hγ.trans_le (hPos x (Ioo_subset_Icc_self hx)))
  · intro x hx
    have hxin := Ioo_subset_Icc_self hx.1
    have hroot : f x = label z+c := hx.2
    apply (le_div_iff₀ hγ).mpr
    rcases le_total X x with h|h
    · have hh := hmono hX hxin h
      change f X-γ*X ≤ f x-γ*x at hh
      rw [hroot] at hh
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith only [hh,(abs_le.mp hcenter).1]
    · have hh := hmono hxin hX h
      change f x-γ*x ≤ f X-γ*X at hh
      rw [hroot] at hh
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith only [hh,(abs_le.mp hcenter).2]

/-- A physical collar is charted by inverting its actual pressure
row in the fixed Cartesian window. The output is in the same maximal
development, is smooth, and has a lower spacing bound without a
minimum over the interior part of the cut. -/
theorem quantitative_physical_collar
    {ε : ℝ} {ξ : Space → State} {i : Family}
    (u : Development (perturbedProblem ε ξ)) (e : Eigen)
    {κ H L R r c C γ T : ℝ} (z : Point) (X : Divergence.Scalar)
    (hSpec : Radius i κ H) (he : 0 < ε) (heq : e = branch i ε)
    (hX : Continuous X) (hr : 0 < r) (hC : 0 < C) (hγ : 0 < γ)
    (hsmall : T < γ*r)
    (hcenter : |e.ℓ (physical u (atLong z (X z))) - (label z+c)| ≤ T)
    (hWindow : ∀ x ∈ Icc (X z-r) (X z+r),
      let p := atLong z x
      p ∈ u.dom ∧ 0 < Cartesian.time 2 p ∧ Cartesian.longitudinal 2 p ∈ Ioo L R ∧
      ContDiffAt ℝ ∞ u.sol p ∧ dist (u.sol p) MHD.rest ≤ κ ∧
      ‖pressureY e.ℓ (jetAt u.sol p)‖ ≤ κ*γ)
    (hNormal : ∀ x ∈ Icc (X z-r) (X z+r),
      γ ≤ pressureX e.ℓ (jetAt u.sol (atLong z x)) ∧
      pressureX e.ℓ (jetAt u.sol (atLong z x)) ≤ C) :
    let k := PressureRows.Chart.mk (physical u)
      (intervalPosition (physical u) e c (fun v => X v-r) (fun v => X v+r)) e
    PressureWord.Smooth k z ∧ k.graph z ∈ u.dom ∧
      (k.u =ᶠ[𝓝 (k.graph z)] u.sol) ∧
      1/C ≤ k.J z ∧ |k.Φ z-X z| ≤ T/γ ∧
      k.Φ z ∈ Ioo (X z-r) (X z+r) ∧ γ ≤ k.normalLabel (k.graph z) := by
  let k := PressureRows.Chart.mk (physical u)
    (intervalPosition (physical u) e c (fun v => X v-r) (fun v => X v+r)) e
  have hPhys (x : ℝ) (hx : x ∈ Icc (X z-r) (X z+r)) :
      DifferentiableAt ℝ (physical u) (atLong z x) := by
    obtain ⟨hd,ht,_,hs,_⟩ := hWindow x hx
    exact (hs.congr_of_eventuallyEq (physical_germ u hd ht)).differentiableAt (by simp)
  have hG (x : ℝ) (hx : x ∈ Icc (X z-r) (X z+r)) :
      atLong z x ∈ RestartGood u e κ L R := by
    obtain ⟨hd,ht,hxL,_,hSt,hY⟩ := hWindow x hx
    have hnx := (hNormal x hx).1
    have hpx := hγ.trans_le hnx
    have hκ := hSpec.pos
    have hκ2 : 0 < 2*κ := by positivity
    have hAd : jetAt u.sol (atLong z x) ∈ admissible e.ℓ MHD.rest (2*κ) := by
      refine ⟨hpx,hSt.trans_lt (by linarith only [hκ]),hY.trans_lt ?_⟩
      exact (mul_le_mul_of_nonneg_left hnx hκ.le).trans_lt
        (mul_lt_mul_of_pos_right (by linarith only [hκ]) hpx)
    exact ⟨hd,ht,hxL,hpx,((admissible_iff hκ2).mp hAd).2⟩
  have hLabel (x : ℝ) (hx : x ∈ Icc (X z-r) (X z+r)) :
      D db (fun p => e.ℓ (physical u p)) (atLong z x) =
        pressureX e.ℓ (jetAt u.sol (atLong z x)) := by
    obtain ⟨hd,ht,_,_,_⟩ := hWindow x hx
    have hD := ((HasD.eval (hPhys x hx) db).linear e.ℓ).value
    rw [hD, ← EntranceCell.jet_germ (physical_germ u hd ht)] <;> rfl
  have hRoot := collar_root_of_drift (physical u) e c z (X z) r T γ hr hγ hsmall
    hcenter hPhys (fun x hx => (hNormal x hx).1.trans_eq (hLabel x hx).symm)
  let x := k.Φ z
  have hx : intervalRoot (physical u) e c (fun v => X v-r) (fun v => X v+r) z x :=
    PressureRows.Chart.intervalPosition_root hRoot.1
  have hxC := Ioo_subset_Icc_self hx.1
  have hs := restart_press_smooth (r := r) (c := c) hSpec he heq hX hG hx (hWindow x hxC).2.2.2.1
  obtain ⟨hSm,hDom,hGerm⟩ := hs
  refine ⟨hSm,hDom,hGerm, k.spacing_floor_of_physical_normal z hSm.valid hC ?_,
    hRoot.2 x hx,hx.1,?_⟩
  · change e.ℓ (D db (physical u) (atLong z x)) ≤ C
    have hj := EntranceCell.jet_germ (physical_germ u (hWindow x hxC).1 (hWindow x hxC).2.1)
    change pressureX e.ℓ (jetAt (physical u) (atLong z x)) ≤ C
    rw [hj]
    exact (hNormal x hxC).2
  · change γ ≤ e.ℓ (D db (physical u) (atLong z x))
    have hj := EntranceCell.jet_germ (physical_germ u (hWindow x hxC).1 (hWindow x hxC).2.1)
    change γ ≤ pressureX e.ℓ (jetAt (physical u) (atLong z x))
    rw [hj]
    exact (hNormal x hxC).1

/-- An ordinary Cartesian jet bound and entrance margins construct the
entire regular collar inverse on the indicated times. All three
smallness tests are in physical units and independent of the minimum
spacing in the cusp-forming core. -/
theorem physical_collar_from_normalized_tent
    {ε : ℝ} {ξ : Space → State} {i : Family}
    (u : Development (perturbedProblem ε ξ))
    {κ H L R a b X₀ r M γ c : ℝ} (z : Space) (X : Divergence.Scalar)
    (hSpec : Radius i κ H) (he : 0 < ε) (hab : a ≤ b)
    (hX : Continuous X) (hX₀ : ∀ t ∈ Icc a b, X (event t z) = X₀)
    (hr : 0 < r) (hM : 0 ≤ M) (hγ : 0 < γ)
    (hAmp : ε*M ≤ κ)
    (hWidth₁ : ‖(fixedSelection i).e.ℓ‖*M*(r+(b-a)) ≤ γ)
    (hWidth₂ : ‖(fixedSelection i).e.ℓ‖*M*(r+(b-a)) ≤ κ*γ/2)
    (hTime : ‖(fixedSelection i).e.ℓ‖*M*(b-a) < γ*r)
    (hStart :
      let p := atLong (event a z) X₀
      let e := branch i ε
      e.ℓ (physical u p) = z 0+c ∧
      2*γ ≤ pressureX e.ℓ (jetAt u.sol p) ∧
      ‖pressureY e.ℓ (jetAt u.sol p)‖ ≤ κ*γ/2)
    (hTent : ∀ t ∈ Icc a b, ∀ x ∈ Icc (X₀-r) (X₀+r),
      let p := atLong (event t z) x
      p ∈ u.dom ∧ 0 < Cartesian.time 2 p ∧ x ∈ Ioo L R ∧ ContDiffAt ℝ ∞ u.sol p ∧
      ∀ α : Word, α.length ≤ 2 → ‖jet α (normalizedState ε u.sol) p‖ ≤ M) :
    ∀ t ∈ Icc a b,
      let k := PressureRows.Chart.mk (physical u)
        (intervalPosition (physical u) (branch i ε) c (fun v => X v-r) (fun v => X v+r))
        (branch i ε)
      PressureWord.Smooth k (event t z) ∧ k.graph (event t z) ∈ u.dom ∧
        (k.u =ᶠ[𝓝 (k.graph (event t z))] u.sol) ∧
        1/(1 + ‖(fixedSelection i).e.ℓ‖*M) ≤ k.J (event t z) ∧
        |k.Φ (event t z)-X₀| ≤ (‖(fixedSelection i).e.ℓ‖*M*(b-a))/γ ∧
        k.Φ (event t z) ∈ Ioo (X₀-r) (X₀+r) ∧
        γ ≤ k.normalLabel (k.graph (event t z)) := by
  let e₀ := (fixedSelection i).e
  let e := branch i ε
  let f := fun p => e.ℓ (physical u p)
  let P := fun t x => atLong (event t z) x
  let D₀ := ‖e₀.ℓ‖*M
  have hD₀ : 0 ≤ D₀ := mul_nonneg (norm_nonneg _) hM
  have hXmem : X₀ ∈ Icc (X₀-r) (X₀+r) := ⟨by linarith,by linarith⟩
  have hfs (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc (X₀-r) (X₀+r)) :
      ContDiffAt ℝ ∞ (physical u) (P t x) := by
    obtain ⟨hd,ht',_,hs,_⟩ := hTent t ht x hx
    exact hs.congr_of_eventuallyEq (physical_germ u hd ht')
  have hf (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc (X₀-r) (X₀+r)) :
      ContDiffAt ℝ ∞ f (P t x) := e.ℓ.contDiff.contDiffAt.comp _ (hfs t ht x hx)
  have hjet (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc (X₀-r) (X₀+r))
      (α : Word) (hα : α.length ≤ 2) :
      ‖jet α (normalizedState ε (physical u)) (P t x)‖ ≤ M := by
    obtain ⟨hd,ht',_,_,hJ⟩ := hTent t ht x hx
    have hg := (physical_germ u hd ht').mono fun p hp =>
      show normalizedState ε (physical u) p = normalizedState ε u.sol p by
        simp only [normalizedState,hp]
    rw [(jet_congr hg α).self_of_nhds]
    exact hJ α hα
  have hJf (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc (X₀-r) (X₀+r))
      (α : Word) (hα : α.length ≤ 2) (hα₀ : α ≠ []) : |jet α f (P t x)| ≤ D₀ := by
    change |jet α (fun p => (e₀.scaled ε).ℓ (physical u p)) (P t x)| ≤ _
    rw [PressureRows.Chart.scaled_pressure_word _ _ _ _ (hfs t ht x hx) α hα₀,
      ← Real.norm_eq_abs]
    exact (e₀.ℓ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hjet t ht x hx α hα) (norm_nonneg _))
  have hfd (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc (X₀-r) (X₀+r))
      (j : Index) : DifferentiableAt ℝ (step j f) (P t x) :=
    (step_smooth (hf t ht x hx) j).differentiableAt (by simp)
  have hDrift (j : Index) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ)
      (hx : x ∈ Icc (X₀-r) (X₀+r)) :
      |step j f (P t x) - step j f (P a X₀)| ≤ D₀*(r+(b-a)) := by
    have hd := physical_window_drift (step j f) z a b X₀ r D₀ D₀ hr.le hD₀ hD₀
      (fun s hs y hy => hfd s hs y hy j)
      (fun s hs y hy => hJf s hs y hy [j,normalIndex] (by simp) (by simp))
      (fun s hs y hy => hJf s hs y hy [j,none] (by simp) (by simp)) t ht x hx
    have hxr : |x-X₀| ≤ r := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have ht' := sub_le_sub_right ht.2 a
    exact hd.trans (by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hxr hD₀)
        (mul_le_mul_of_nonneg_left ht' hD₀))
  have hRow (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc (X₀-r) (X₀+r))
      (j : Index) :
      step j f (P t x) = e.ℓ ((jetAt u.sol (P t x)).2 (Cartesian.e j)) := by
    obtain ⟨hd,ht',_,_,_⟩ := hTent t ht x hx
    have hD := ((HasD.eval ((hfs t ht x hx).differentiableAt (by simp))
      (Cartesian.e j)).linear e.ℓ).value
    change D (Cartesian.e j) f (P t x) = _
    rw [hD]
    change e.ℓ ((jetAt (physical u) (P t x)).2 (Cartesian.e j)) = _
    rw [EntranceCell.jet_germ (physical_germ u hd ht')]
  have ha := left_mem_Icc.mpr hab
  have hdStart := hStart
  change f (P a X₀) = z 0+c ∧ 2*γ ≤ pressureX e.ℓ (jetAt u.sol (P a X₀)) ∧
    ‖pressureY e.ℓ (jetAt u.sol (P a X₀))‖ ≤ κ*γ/2 at hdStart
  intro t ht
  have hXt := hX₀ t ht
  have hDiff (s : ℝ) (hs : s ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc (X₀-r) (X₀+r)) :
      DifferentiableAt ℝ f (P s x) := (hf s hs x hx).differentiableAt (by simp)
  have hcD := physical_window_drift f z a b X₀ r D₀ D₀ hr.le hD₀ hD₀ hDiff
    (fun s hs x hx => hJf s hs x hx [normalIndex] (by simp) (by simp))
    (fun s hs x hx => hJf s hs x hx [none] (by simp) (by simp)) t ht X₀ hXmem
  rw [sub_self,abs_zero,mul_zero,zero_add,hdStart.1] at hcD
  have hLabel : label (event t z) = z 0 := by
    change label (t • dt + Cartesian.spatial 2 z) = z 0
    rw [map_add,map_smul,label_t,smul_zero,zero_add] <;> rfl
  have hcenter : |f (P t (X (event t z))) - (label (event t z)+c)| ≤ D₀*(b-a) := by
    rw [hXt,hLabel]
    exact hcD.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hD₀)
  have hNorm (x : ℝ) (hx : x ∈ Icc (X₀-r) (X₀+r)) :
      γ ≤ pressureX e.ℓ (jetAt u.sol (P t x)) ∧ pressureX e.ℓ (jetAt u.sol (P t x)) ≤ 1+D₀ := by
    have hh := (hDrift normalIndex t ht x hx).trans hWidth₁
    have hu := hJf t ht x hx [normalIndex] (by simp) (by simp)
    change |step normalIndex f (P t x)| ≤ D₀ at hu
    rw [hRow t ht x hx, hRow a ha X₀ hXmem] at hh
    rw [hRow t ht x hx] at hu
    change |pressureX e.ℓ (jetAt u.sol (P t x)) -
       pressureX e.ℓ (jetAt u.sol (P a X₀))| ≤ γ at hh
    change |pressureX e.ℓ (jetAt u.sol (P t x))| ≤ D₀ at hu
    constructor
    · linarith only [(abs_le.mp hh).1,hdStart.2.1]
    · linarith only [(abs_le.mp hu).2]
  have hWin (x : ℝ) (hx : x ∈ Icc (X₀-r) (X₀+r)) :
      P t x ∈ u.dom ∧ 0 < Cartesian.time 2 (P t x) ∧
      Cartesian.longitudinal 2 (P t x) ∈ Ioo L R ∧
      ContDiffAt ℝ ∞ u.sol (P t x) ∧ dist (u.sol (P t x)) MHD.rest ≤ κ ∧
      ‖pressureY e.ℓ (jetAt u.sol (P t x))‖ ≤ κ*γ := by
    obtain ⟨hd,ht',hxLR,hs,_⟩ := hTent t ht x hx
    refine ⟨hd,ht',?_,hs,?_,?_⟩
    · change label (atLong (event t z) x) ∈ Ioo L R
      rwa [PressureRows.Chart.atLong_label]
    · have hw : ‖normalizedState ε (physical u) (P t x)‖ ≤ M := hjet t ht x hx [] (by simp)
      have hEq : ε • normalizedState ε (physical u) (P t x) = u.sol (P t x)-MHD.rest := by
        rw [normalizedState,smul_inv_smul₀ he.ne',EntranceCell.on_domain u hd]
      rw [dist_eq_norm,← hEq,norm_smul,Real.norm_eq_abs,abs_of_pos he]
      exact (mul_le_mul_of_nonneg_left hw he.le).trans hAmp
    · have hκγ := mul_nonneg hSpec.pos.le hγ.le
      rw [pi_norm_le_iff_of_nonneg hκγ]
      intro j
      have hh := (hDrift (sideIndex j) t ht x hx).trans hWidth₂
      rw [hRow t ht x hx,hRow a ha X₀ hXmem] at hh
      have h0j := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ κ*γ/2)).mp hdStart.2.2 j
      change |pressureY e.ℓ (jetAt u.sol (P t x)) j -
        pressureY e.ℓ (jetAt u.sol (P a X₀)) j| ≤ κ*γ/2 at hh
      rw [Real.norm_eq_abs] at h0j ⊢
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,(abs_le.mp h0j).1],
        by linarith only [(abs_le.mp hh).2,(abs_le.mp h0j).2]⟩
  have hout := quantitative_physical_collar u e (L := L) (R := R)
    (r := r) (c := c) (C := 1+D₀) (γ := γ) (T := D₀*(b-a))
    (event t z) X hSpec he rfl hX hr (by positivity) hγ hTime hcenter
    (by intro x hx; exact hWin x (by simpa only [hXt] using hx))
    (by intro x hx; exact hNorm x (by simpa only [hXt] using hx))
  simpa only [hXt] using hout

/-- On a core--collar overlap, the physical root and the incoming
pressure chart agree as germs. Thus the collar bounds apply to the
same differentiated state as the core energy, not to a chosen
second pressure chart with unverified matching. -/
theorem physical_collar_matches_prefix
    {ε : ℝ} {ξ : Space → State} (u : Development (perturbedProblem ε ξ))
    (q : PressureRows.Chart) (e : Eigen) (z : Point) (X : Divergence.Scalar)
    {κ L R r c : ℝ} (hX : Continuous X) (hs : PressureWord.Smooth q z)
    (he : q.e = e) (hInside : q.Φ z ∈ Ioo (X z-r) (X z+r))
    (hField : physical u =ᶠ[𝓝 (q.graph z)] q.u)
    (hLevel : ∀ᶠ w in 𝓝 z, q.e.ℓ (q.U w) = label w+c)
    (hWin : ∀ x ∈ Icc (X z-r) (X z+r), atLong z x ∈ RestartGood u e κ L R) :
    let k := PressureRows.Chart.mk (physical u)
      (intervalPosition (physical u) e c (fun v => X v-r) (fun v => X v+r)) e
    SameChartGerm q k z := by
  have hcoord : ∀ᶠ w in 𝓝 z, e.ℓ (physical u (atLong w (q.Φ w))) = label w+c := by
    filter_upwards [hLevel,hField.comp_tendsto hs.valid.graph_smooth.continuousAt.tendsto]
      with w hw hf
    change physical u (q.graph w) = q.u (q.graph w) at hf
    change e.ℓ (physical u (q.graph w)) = label w+c
    rw [hf, ← he]
    exact hw
  exact ⟨he.symm,PressureRows.Chart.intervalPosition_agrees
    (hX.sub continuous_const).continuousAt (hX.add continuous_const).continuousAt
    hs.graph.continuousAt hInside hcoord (restart_press_unique_near hX hWin),hField⟩

/-- Select the fixed collar radius before the Cauchy amplitude.
The time window of length (2ε^{50}) then fits the quantitative
pressure inversion tests. -/
theorem fixed_collar_scales {W A M κ γ : ℝ}
    (hW : 0 < W) (hκ : 0 < κ) (hγ : 0 < γ) :
    ∃ r ∈ Ioo (0:ℝ) W, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε*M ≤ κ ∧ A*(r+2*ε^50) ≤ γ ∧
      A*(r+2*ε^50) ≤ κ*γ/2 ∧ A*(2*ε^50) < γ*r := by
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, A*r < γ :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simpa using hγ))
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, A*r < κ*γ/2 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simpa using (div_pos (mul_pos hκ hγ) (by norm_num : (0:ℝ) < 2))))
  have hex : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0:ℝ) W ∧ A*r < γ ∧ A*r < κ*γ/2 := by
    filter_upwards [Ioo_mem_nhdsGT hW,h1,h2] with r hr h1r h2r
    exact ⟨hr,h1r,h2r⟩
  obtain ⟨r,hr,hr1,hr2⟩ := hex.exists
  let τ := fun ε : ℝ => 2*ε^50
  have hc : Continuous τ := continuous_const.mul (continuous_id.pow 50)
  have hA : Continuous (fun ε => A*(r+τ ε)) :=
    continuous_const.mul (continuous_const.add hc)
  refine ⟨r,hr,eventually_nhdsWithin_of_eventually_nhds ?_⟩
  filter_upwards [
      (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using hκ : (fun ε : ℝ => ε*M) 0 < κ),
      hA.continuousAt.eventually_lt continuousAt_const (by simpa [τ] using hr1),
      hA.continuousAt.eventually_lt continuousAt_const (by simpa [τ] using hr2),
      (continuous_const.mul hc).continuousAt.eventually_lt continuousAt_const
        (by simpa [τ] using mul_pos hγ hr.1)] with ε hε hR1 hR2 hT
  exact ⟨hε.le,hR1.le,hR2.le,hT⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
