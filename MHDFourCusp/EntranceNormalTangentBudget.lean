import MHDFourCusp.EntranceTiltedNormalRecovery
import MHDFourCusp.TiltedCurlScaled
import MHDFourCusp.RecoveryProductShift

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2100000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open scoped ContDiff

/-- The tangent and geometry inputs to normal recovery come from the
same pulled words in the energy. The physical transverse derivative
can restore a clock letter; the three-tenths reserve covers it. -/
theorem entrance_normal_tangent_budget
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (i : Index) (N : ℕ) (m ε G A₀ : ℝ)
    (hi : i ∈ α) (hN : α.length = N)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g (α.erase i) (state q)) (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hG : |(g x)⁻¹| ≤ G) (hA : ∀ j : Axis, |entranceClockSlope t g j x| ≤ A₀) :
    let F := affineClock t d₀ g
    let p := F x
    let H := Top.entranceWordColumn q t d₀ g (α.erase i)
    let X := PressureEnergy.Graph.diff H p
    m^(power α + 3/10) * ‖(q.J p • Recovery.tangent X, ε • Recovery.geometry X)‖ ≤
      (1+G+A₀) * pulledScaledSize q F ε N m x := by
  intro F p H X
  let z := state q ∘ F
  let β := α.erase i
  let J := q.J p
  let S := pulledScaledSize q F ε N m x
  let weight := m^(power α+3/10)
  let R := 1+G+A₀
  let y := gradient (jet β z) x
  have hweight : 0 ≤ weight := Real.rpow_nonneg hm.le _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hG₀ := (abs_nonneg _).trans hG
  have hA₀ := (abs_nonneg _).trans (hA 0)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hJ₀ : 0 ≤ J := hm.le.trans hmin
  have hJs : J ≤ Real.sqrt J := by
    have hs : Real.sqrt J ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hJ
    have ht := mul_nonneg (Real.sqrt_nonneg J) (sub_nonneg.mpr hs)
    nlinarith only [ht,Real.sq_sqrt hJ₀]
  have hw (j : Index) :
      weight * ‖J • (y j).2.2‖ ≤ S ∧ weight * ‖ε • (y j).2.1‖ ≤ S := by
    let γ := j :: β
    have hγ : 0 < γ.length := by simp [γ]
    have hγN : γ.length ≤ N := by
      simpa only [γ,β,List.length_cons,(Recovery.removed hi hN).1] using (le_rfl : N ≤ N)
    have hdeg := shift_le hi j
    have hyj : y j = pulledStateJet q F γ x := by
      change step j (jet β z) x = jet (j :: β) z x
      rw [jet_cons,commute hq]
    have hEst := pulled_scaled_geometry_and_state q F ε x hm hJ₀ hJ hγ hγN
    let w := pulledStateJet q F γ x
    have hG' : ‖ε • w.2.1‖ ≤ ‖SmallDensity.scaled ε w -
        Frame.πH (Fin 2) State (SmallDensity.scaled ε w)‖ := by
      rw [Frame.complement]
      change ‖ε • w.2.1‖ ≤ ‖(w.1,ε • w.2.1,(0 : PressureWord.H))‖
      exact (norm_fst_le (ε • w.2.1,(0 : PressureWord.H))).trans (norm_snd_le (w.1,ε • w.2.1,(0 : PressureWord.H)))
    have hW' : ‖w.2.2‖ ≤ ‖SmallDensity.scaled ε w‖ :=
      (norm_snd_le (SmallDensity.scaled ε w).2).trans (norm_snd_le _)
    rw [hyj]
    constructor
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hJ₀]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hJs hW' (norm_nonneg _)
        (Real.sqrt_nonneg _)) hweight).trans ?_
      exact weaken hm (hmin.trans hJ) hdeg (by positivity) hEst.2
    · refine (mul_le_mul_of_nonneg_left hG' hweight).trans ?_
      exact weaken hm (hmin.trans hJ) hdeg (norm_nonneg _) hEst.1
  let f := nativeAffineWord t d₀ g β (state q)
  have hsteps (j : Axis) := native_affine_word_steps t d₀ g β x (state q) j
    ht hb (hy j) hg h0 hgb hInv hL
  have htime : X .t = StripNorm.column ((g x)⁻¹ • y none) := by
    change PressureEnergy.Graph.diff (fun w => StripNorm.column (f w)) p .t = _
    rw [column_diff hL]
    exact congrArg StripNorm.column (hsteps 0).1
  have hside (j : Axis) : X (.y j) = StripNorm.column (y (sideIndex j) -
      entranceClockSlope t g j x • y none) := by
    change PressureEnergy.Graph.diff (fun w => StripNorm.column (f w)) p (.y j) = _
    rw [column_diff hL]
    exact congrArg StripNorm.column (hsteps j).2.2
  have htime' : weight * ‖J • ((X .t).v,(X .t).w)‖ ≤ R*S := by
    rw [htime]
    change weight * ‖J • ((g x)⁻¹ • (y none).2.2)‖ ≤ _
    rw [smul_comm J, norm_smul,Real.norm_eq_abs,mul_left_comm]
    exact (mul_le_mul hG (hw none).1 (by positivity) hG₀).trans
      (mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) hS)
  have hadd (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
      (c l : ℝ) (a b : P) (hl : |l| ≤ A₀)
      (ha : weight * ‖c • a‖ ≤ S) (hb : weight * ‖c • b‖ ≤ S) :
      weight * ‖c • (a - l • b)‖ ≤ R*S := by
    rw [smul_sub,smul_comm c l]
    have hlb : ‖l • (c • b)‖ = |l| * ‖c • b‖ := by rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ weight * (‖c • a‖ + ‖l • (c • b)‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hweight
      _ = weight*‖c • a‖ + |l| *(weight*‖c • b‖) := by rw [hlb]; ring
      _ ≤ S+A₀*S := add_le_add ha (mul_le_mul hl hb (by positivity) hA₀)
      _ = (1+A₀)*S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) hS
  have hsideState (j : Axis) : weight * ‖J • ((X (.y j)).v,(X (.y j)).w)‖ ≤ R*S := by
    rw [hside j]
    change weight * ‖J • ((y (sideIndex j)).2.2 -
      entranceClockSlope t g j x • (y none).2.2)‖ ≤ _
    exact hadd _ J _ _ _ (hA j) (hw (sideIndex j)).1 (hw none).1
  have hsideGeom (j : Axis) : weight * ‖ε • ((X (.y j)).j,(X (.y j)).k)‖ ≤ R*S := by
    rw [hside j]
    change weight * ‖ε • ((y (sideIndex j)).2.1 -
      entranceClockSlope t g j x • (y none).2.1)‖ ≤ _
    exact hadd _ ε _ _ _ (hA j) (hw (sideIndex j)).2 (hw none).2
  have hfun {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (s : ℝ) (b : Axis → P)
      (h : ∀ j, weight * ‖s • b j‖ ≤ R*S) :
      weight * ‖s • b‖ ≤ R*S := by
    have hπ : ‖weight • (s • b)‖ ≤ R*S := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hR hS)).mpr
      intro j
      rw [Pi.smul_apply,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hweight]
      exact h j
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hweight] using hπ
  change weight * ‖(J • (((X .t).v,(X .t).w),fun j : Axis => ((X (.y j)).v,(X (.y j)).w)),
    ε • (fun j : Axis => ((X (.y j)).j,(X (.y j)).k)))‖ ≤ _
  rw [Prod.norm_def,mul_max_of_nonneg _ _ hweight,max_le_iff]
  refine ⟨?_,hfun ε _ hsideGeom⟩
  rw [Prod.norm_def,mul_max_of_nonneg _ _ hweight,max_le_iff]
  exact ⟨htime',hfun J _ hsideState⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_normal_tangent_budget
