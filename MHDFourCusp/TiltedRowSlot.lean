import MHDFourCusp.TiltedRowResidual
/-!
# Bounds for a spatial derivative hitting the time coefficient

The single replacement costs at most 3/10 in the word weight.
Only the residual input needs a square root of J. No derivative of
the spacing in the time direction is estimated here.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis Eigen D dy)
open Recovery.Product
open scoped ContDiff

theorem time_slot_norms (w : Q) (ε : ℝ) (he : 0 ≤ ε) (he₁ : ε ≤ 1) :
    let z := SmallDensity.scaled ε w
    ‖geometrySlot ε w‖ ≤ ‖z - Frame.πH (Fin 2) State z‖ ∧
    ‖residualSlot w‖ ≤ ‖z‖ := by
  intro z
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    cases j with
    | some j => simp [geometrySlot,Pi.single_apply]
    | none =>
      rw [geometrySlot,Pi.single_eq_same,Frame.complement]
      change ‖(ε • w.1,ε • w.2.1,(0 : H))‖ ≤ ‖(w.1, ε • w.2.1,(0 : H))‖
      rw [Prod.norm_def,Prod.norm_def (w.1,_),norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
      exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) he₁) le_rfl
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    cases j with
    | some j => simp [residualSlot,Pi.single_apply]
    | none =>
      rw [residualSlot,Pi.single_eq_same]
      change ‖((0:State),(0:Normal.Geometry (Fin 2)),w.2.2)‖ ≤ ‖z‖
      rw [Prod.norm_def,Prod.norm_def ((0 : Normal.Geometry (Fin 2)),w.2.2),
        norm_zero,norm_zero,max_eq_right (norm_nonneg _),max_eq_right (norm_nonneg _)]
      exact (norm_snd_le z.2).trans (norm_snd_le z)

theorem time_slots (q : Chart) (F : Point → Point) (x : Point)
    {α : Word} {i : Index} {N : ℕ} {m ε : ℝ}
    (hi : i ∈ α) (hN : α.length ≤ N)
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 ≤ ε) (he₁ : ε ≤ 1) :
    let S := pulledScaledSize q F ε N m x
    let w := pulledStateJet q F (none :: α.erase i) x
    let u := m ^ (power α + 3/10)
    u * ‖geometrySlot ε w‖ ≤ S ∧ u * (Real.sqrt (q.J (F x)) * ‖residualSlot w‖) ≤ S := by
  intro S w u
  have hβ : (none :: α.erase i).length ≤ N := (Recovery.removed hi rfl).1.le.trans hN
  have h := pulled_scaled_geometry_and_state q F ε x hm (hm.le.trans hmin) hJ (by simp) hβ
  have h' := time_slot_norms w ε he he₁
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  exact ⟨(mul_le_mul_of_nonneg_left h'.1 hu).trans
      (weaken hm (hmin.trans hJ) (shift_le hi none) (norm_nonneg _) h.1),
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h'.2 (Real.sqrt_nonneg _)) hu).trans
      (weaken hm (hmin.trans hJ) (shift_le hi none)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) h.2)⟩

def timeSlotCost (P L K₀ K₁ B H₁ : ℝ) : ℝ :=
  (1+2*P) * (L*B + (H₁*K₀ + K₁*B))

theorem time_slot_cost_nonneg {P L K₀ K₁ B H₁ : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hK₀ : 0 ≤ K₀)
    (hK₁ : 0 ≤ K₁) (hB : 0 ≤ B) (hH : 0 ≤ H₁) :
    0 ≤ timeSlotCost P L K₀ K₁ B H₁ := by unfold timeSlotCost; positivity

private theorem time_slot_algebra (out : Rows →L[ℝ] State) (X Y Z : Grad Q →L[ℝ] Rows)
    (v w : Grad Q) {P L K₀ K₁ B H₁ d J u S : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hK₀ : 0 ≤ K₀)
    (hK₁ : 0 ≤ K₁) (hB : 0 ≤ B) (hH : 0 ≤ H₁)
    (hJ : 0 ≤ J) (hJ₁ : J ≤ 1) (hu : 0 ≤ u) (hd : |d| ≤ H₁*Real.sqrt J)
    (hOut : ‖out‖ ≤ 1+2*P) (hX : ‖X‖ ≤ L*B) (hY : ‖Y‖ ≤ K₀) (hZ : ‖Z‖ ≤ K₁*B)
    (hv : u * ‖v‖ ≤ S) (hw : u * (Real.sqrt J * ‖w‖) ≤ S) :
    u * ‖out (X v) + (d • out (Y w) + J • out (Z w))‖ ≤
      timeSlotCost P L K₀ K₁ B H₁*S := by
  let R := 1+2*P
  have hR : 0 ≤ R := by unfold R; positivity
  have norm (A : Grad Q →L[ℝ] Rows) (z : Grad Q) {c : ℝ} (h : ‖A‖ ≤ c) :
      ‖out (A z)‖ ≤ R*(c*‖z‖) :=
    (out.le_opNorm _).trans (mul_le_mul hOut ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _) hR)
  have hroot : J ≤ Real.sqrt J := by
    have hsq : J^2 ≤ J := by rw [sq]; exact mul_le_of_le_one_right hJ hJ₁
    exact (Real.le_sqrt hJ hJ).mpr hsq
  have h₁ : u * ‖out (X v)‖ ≤ R*(L*B)*S := by
    refine (mul_le_mul_of_nonneg_left (norm X v hX) hu).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ R*(L*B)))
    ring
  have h₂ : u * ‖d • out (Y w)‖ ≤ R*(H₁*K₀)*S := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hd (norm Y w hY) (norm_nonneg _) (by positivity)) hu).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ R*(H₁*K₀)))
    ring
  have h₃ : u * ‖J • out (Z w)‖ ≤ R*(K₁*B)*S := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hJ]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hroot (norm Z w hZ) (norm_nonneg _) (Real.sqrt_nonneg _)) hu).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ R*(K₁*B)))
    ring
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add le_rfl (norm_add_le _ _))) hu).trans ?_
  rw [mul_add,mul_add]
  exact (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq (by unfold R timeSlotCost; ring)

theorem unit_step_bound (e : Eigen) (θ : Point → InterceptParam)
    (x : Point) (i : Index) {K B : ℝ}
    (hr : (symbols e).RegularAt (θ x).1) (hg : (θ x).2.1 ≠ 0)
    (hθ : ContDiffAt ℝ ∞ θ x)
    (hK : ‖fderiv ℝ (unitTilted e) (θ x)‖ ≤ K) (hB : ‖step i θ x‖ ≤ B) :
    ‖step i (unitTilted e ∘ θ) x‖ ≤ K*B := by
  have h := (unitTilted_smooth e (θ x) hr hg).differentiableAt (by simp)
  have h₁ : step i (unitTilted e ∘ θ) x = fderiv ℝ (unitTilted e) (θ x) (step i θ x) := by
    change fderiv ℝ (unitTilted e ∘ θ) x (Cartesian.e i) = _
    rw [fderiv_comp x h (hθ.differentiableAt (by simp))]
    rfl
  rw [h₁]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hK hB (norm_nonneg _) ((norm_nonneg (fderiv ℝ (unitTilted e) (θ x))).trans hK))

theorem physical_time_slot (q : Chart) (e : Eigen)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (i : Index) (N : ℕ) (m ε P L K₀ K₁ B H₁ : ℝ)
    (hi : i ∈ α) (hin : i ≠ none) (hN : α.length ≤ N)
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hs : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ j : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let θ : Point → InterceptParam := fun y => (zN y, g y, lowerClockSlope t g y)
    let b := c q (F x)
    let A := entrancePressureOperator q t d₀ g
    let Y := timeMask (jet (α.erase i) (gradient z) x)
    0 ≤ P → 0 ≤ H₁ → (∀ j, ‖b.C j‖ ≤ P) →
    ‖fderiv ℝ (tiltedCoeff e) (θ x)‖ ≤ L →
    ‖unitTilted e (θ x)‖ ≤ K₀ →
    ‖fderiv ℝ (unitTilted e) (θ x)‖ ≤ K₁ →
    ‖step i θ x‖ ≤ B →
    (∀ j ∈ α, j ≠ none → |step j (q.J ∘ F) x| ≤ H₁*Real.sqrt (q.J (F x))) →
    m ^ (power α + 3/10) * ‖lowerSpatialPre b (step i A x Y)‖ ≤
      timeSlotCost P L K₀ K₁ B H₁ * pulledScaledSize q F ε N m x := by
  intro F z zN θ b A Y hP hH hC hL hK₀ hK₁ hB hd
  let w := pulledStateJet q F (none :: α.erase i) x
  have hY : Y = Pi.single none w := by
    change (Pi.single none (jet (α.erase i) (gradient (state q ∘ affineClock t d₀ g)) x none) : Grad Q) = _
    rw [jet_gradient hz,← jet_cons] <;> rfl
  have hn : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hθ : ContDiffAt ℝ ∞ θ x := hn.prodMk (hg.prodMk (contDiffAt_pi.mpr ha))
  have hA := row_step_bound e θ x i hr.self_of_nhds hgn hθ hL hB
  have hU := unit_step_bound e θ x i hr.self_of_nhds hgn hθ hK₁ hB
  have h := time_slots q F x hi hN hm hmin hJ he.le he₁
  have hstep := residual_time_step b q e t d₀ g x i w ε he heq hs hz hg hgn ha hr
  rw [hY]
  change _ * ‖lowerSpatialPre b (step i (entrancePressureOperator q t d₀ g) x (Pi.single none w))‖ ≤ _
  rw [hstep]
  exact time_slot_algebra (lowerSpatialPre b) _ _ _ _ _ hP
    ((norm_nonneg (fderiv ℝ (tiltedCoeff e) (θ x))).trans hL) ((norm_nonneg (unitTilted e (θ x))).trans hK₀)
    ((norm_nonneg (fderiv ℝ (unitTilted e) (θ x))).trans hK₁) ((norm_nonneg (step i θ x)).trans hB) hH
    (hm.le.trans hmin) hJ (Real.rpow_nonneg hm.le _) (hd i hi hin)
    (row_pre_norm b P hP hC) hA hK₀ hU h.1 h.2

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.physical_time_slot
