import MHDFourCusp.TiltedMaterialRegular

/-!
# Obtaining the cut bounds from low derivatives

Along the material direction the clock restores the native drift.
The directional derivative of the physical projection carries the
small derivative of R against the fixed row ℓ. No inverse power of
the amplitude survives this product.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

open PressureEnergy (Mat partial_eq)

theorem partial_drift (G : Graph) (p : Point) (hG : G.FrameC1 p)
    (j : PressureEnergy.Dir) (i : Axis) :
    partialD j (G.C i) p =
      partialD j (G.fields.D i) p + partialD j (G.d i) p • ContinuousLinearMap.id ℝ State := by
  let I := ContinuousLinearMap.id ℝ State
  have ht := (hG.d i).differentiableAt le_rfl
  have hu := (hG.D i).differentiableAt le_rfl
  have hc := (hG.C i).differentiableAt le_rfl
  have h := ((HasD.eval hu (vec j)).add
    ((HasD.eval ht (vec j)).smul (HasD.const p (vec j) I))).value
  rw [smul_zero, add_zero] at h
  rw [partial_eq hc, partial_eq hu, partial_eq ht]
  exact h

private theorem drift_identity (x : ℝ) : ‖x • ContinuousLinearMap.id ℝ State‖ = |x| := by
  exact (norm_smul x (ContinuousLinearMap.id ℝ State)).trans
    (by rw [Real.norm_eq_abs,ContinuousLinearMap.norm_id,mul_one])

theorem drift_bound (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (p : Point)
    (hG : (PressureEnergy.Solution.graph q cut ν).FrameC1 p)
    {ε P : ℝ} (he₁ : ε ≤ 1) (h : SmallChange.Bounds q p ε P)
    (j : PressureEnergy.Dir) (i : Axis) :
    |partialD j ((base q).d i) p| ≤ 2 * P := by
  let G := PressureEnergy.Solution.graph q cut ν
  let I := ContinuousLinearMap.id ℝ State
  have hP := zero_le_one.trans h.one
  have h₁ : ‖partialD j (G.C i) p‖ ≤ P :=
    (h.dC j i).trans (mul_le_of_le_one_right hP he₁)
  have h₂ : ‖partialD j (G.fields.D i) p‖ ≤ P :=
    (h.dD j i).trans (mul_le_of_le_one_right hP he₁)
  have h₃ := (norm_sub_le (partialD j (G.C i) p)
    (partialD j (G.fields.D i) p)).trans (add_le_add h₁ h₂)
  rw [partial_drift G p hG,add_sub_cancel_left,drift_identity, ← two_mul] at h₃
  exact h₃

def alongCost (P H : ℝ) := H + P * H + 2 * (2 * H)

theorem along_cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → Point} {x : Point} {L : Point} {c : Coeff} {g P H : ℝ}
    (hF : HasD x L F (g • (dt + c.σ • db - ∑ j, c.d j • dy j)))
    (hσ : |c.σ| ≤ P) (hd : ∀ i, |c.d i| ≤ (7/4 : ℝ))
    {f : Point → E} (hf : DifferentiableAt ℝ f (F x)) (h : ∀ j, ‖partialD j f (F x)‖ ≤ H) :
    ‖D L (f ∘ F) x‖ ≤ |g| * alongCost P H := by
  let N := dt + c.σ • db - ∑ j, c.d j • dy j
  let p := F x
  have hN : D N f p = c.D₀ (fun j => partialD j f p) := by
    simp only [D, N, map_add, map_smul, map_sub, map_sum]
    change c.D₀ (fun j => fderiv ℝ f p (vec j)) = _
    have hi : (fun j => fderiv ℝ f p (vec j)) = (fun j => partialD j f p) :=
      funext fun j => (partial_eq hf j).symm
    rw [hi]
  have hd' : D L (f ∘ F) x = g • D N f p := by
    refine ((HasD.eval hf (g • N)).comp hF).value.trans ?_
    simp only [D,map_smul,p]
  rw [hd',hN]
  exact scalar_le le_rfl (along_norm (w := fun j => partialD j f p) hσ hd h)

theorem projection_direction {q : Chart} {F : Point → Point} {x L : Point}
    {ε P A : ℝ} (he : 0 < ε) (h : SmallChange.Bounds q (F x) ε P)
    (hR : DifferentiableAt ℝ (fun y => (q.frame (F y)).R) x)
    (hA : ‖D L (fun y => (q.frame (F y)).R) x‖ ≤ A*ε) :
    let b := fun y => (c q (F y)).P
    DifferentiableAt ℝ b x ∧ ‖D L b x‖ ≤ P*A := by
  intro b
  let ℓ := q.e.ℓ
  let R := fun y => (q.frame (F y)).R
  let S := ContinuousLinearMap.smulRightL ℝ State State ℓ
  let I := ContinuousLinearMap.id ℝ State
  have hp : HasD x L b (0 - ℓ.smulRight (D L R x)) :=
    (HasD.const x L I).sub ((HasD.eval hR L).linear S)
  refine ⟨hp.diff,?_⟩
  have hP := zero_le_one.trans h.one
  rw [hp.value, zero_sub, norm_neg, ContinuousLinearMap.norm_smulRight_apply]
  refine (mul_le_mul h.ell hA (norm_nonneg _) (div_nonneg hP he.le)).trans_eq ?_
  field_simp
  ring

def materialRateCost (P B : ℝ) := 2 * (B*2 + B*alongCost P (2*P))

def materialProjectionCost (P B : ℝ) := B * pCost P + P * (B*alongCost P P)

def cutCost (P B H : ℝ) :=
  B + materialRateCost P B + materialProjectionCost P B + B * alongCost P H + 2*P

/-- The data on the lapse and gradients involve no derivative of a word. -/
structure CutGeometry (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (B : ℝ) : Prop where
  lapse : |g x| ≤ B
  slope : ∀ i, |D (direction (c q (affineClock t d₀ g x))
    (lowerClockSlope t g x) (g x)) (fun y => lowerClockSlope t g y i) x| ≤ B
  normal : |D db (q.J ∘ affineClock t d₀ g) x| ≤ B * Real.sqrt (q.J (affineClock t d₀ g x))
  side : ∀ i, |D (dy i) (q.J ∘ affineClock t d₀ g) x| ≤ B * Real.sqrt (q.J (affineClock t d₀ g x))

theorem rate_direction {G : Graph} {F : Point → Point} {L x : Point}
    {a : Point → Axis → ℝ} {P B : ℝ}
    (ha : ∑ i, |a x i| ≤ (1/4 : ℝ)) (hd : ∀ i, |G.d i (F x)| ≤ (7/4 : ℝ))
    (ha₁ : ∀ i, DifferentiableAt ℝ (fun y => a y i) x)
    (hd₁ : ∀ i, DifferentiableAt ℝ (G.d i ∘ F) x)
    (ha' : ∀ i, |D L (fun y => a y i) x| ≤ B)
    (hd' : ∀ i, |D L (G.d i ∘ F) x| ≤ B * alongCost P (2*P)) :
    |D L (fun y => rho (G.c (F y)) (a y)) x| ≤ materialRateCost P B := by
  let da := fun i => D L (fun y => a y i) x
  let dd := fun i => D L (G.d i ∘ F) x
  let r := fun i => da i * G.d i (F x) + a x i * dd i
  have hr (i : Axis) : HasD x L (fun y => a y i * G.d i (F y)) (r i) :=
    (HasD.eval (ha₁ i) L).smul (HasD.eval (hd₁ i) L)
  have h : HasD x L (fun y => rho (G.c (F y)) (a y)) (0 + ∑ i, r i) :=
    (HasD.const x L 1).add (HasD.sum hr)
  rw [h.value, zero_add]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply axis_two
  intro i
  have hB := (abs_nonneg _).trans (ha' i)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (ha' i) ((hd i).trans (by norm_num)) (abs_nonneg _) hB)
    ((mul_le_of_le_one_left (abs_nonneg _) (axis_small ha i)).trans (hd' i))

theorem CutGeometry.bounds {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point}
    {g : Point → ℝ} {x : Point} {ε P B H : ℝ} (b : CutGeometry q t d₀ g x B)
    (cut : ℝ → ℝ) (ν : ℝ) (he : 0 < ε) (he₁ : ε ≤ 1)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (hgt : D dt g x = 0) (hgb : D db g x = 0) :
    let G := PressureEnergy.Solution.graph q cut ν
    let p := affineClock t d₀ g x
    G.FrameC1 p → (∀ i : Axis, |G.d i p| ≤ 7/4) →
    (∑ i, |lowerClockSlope t g x i| ≤ (1/4 : ℝ)) → MetricDerivative G p H →
    CutBounds G t d₀ g x (cutCost P B H) := by
  intro G p hG hd ha hH
  let F := affineClock t d₀ g
  let a := lowerClockSlope t g
  let L := direction (G.c p) (a x) (g x)
  have hB := (abs_nonneg _).trans b.lapse
  have hP := zero_le_one.trans h.one
  have hH₀ : 0 ≤ H := (norm_nonneg (partialD .a G.fields.A p)).trans (hH .a)
  have h₀ : 0 ≤ materialRateCost P B := by unfold materialRateCost alongCost; positivity
  have h₁ : 0 ≤ materialProjectionCost P B := by unfold materialProjectionCost alongCost pCost; positivity
  have h₂ : 0 ≤ B * alongCost P H := by unfold alongCost; positivity
  have h₃ : B ≤ cutCost P B H := by unfold cutCost; linarith only [h₀,h₁,h₂,hP]
  have hF := pull_direction (G.c p) t d₀ g x ht hb hy (hg.differentiableAt (by decide)) hgt hgb
  have hh (i : Axis) : DifferentiableAt ℝ (fun y => a y i) x :=
    t.differentiableAt.mul (HasD.mixed hg L (dy i)).diff
  have hDrift (i : Axis) : |D L (G.d i ∘ F) x| ≤ B * alongCost P (2*P) := by
    rw [← Real.norm_eq_abs]
    refine (along_cut (f := G.d i) (H := 2*P) hF (sigma_le he₁ h) hd ((hG.d i).differentiableAt le_rfl)
      (fun j => ?_)).trans (mul_le_mul_of_nonneg_right b.lapse
        (by unfold alongCost; positivity))
    rw [Real.norm_eq_abs]
    exact drift_bound q cut ν p hG he₁ h j i
  refine ⟨b.lapse.trans h₃, ?_, ?_, ?_, ?_,
    b.normal.trans (mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _)),
    fun i => (b.side i).trans (mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg _))⟩
  · refine (rate_direction (G := G) (F := F) (a := a) ha hd hh
      (fun i => ((hG.d i).differentiableAt le_rfl).comp x hF.diff) b.slope hDrift).trans ?_
    unfold cutCost
    linarith only [hB,h₁,h₂,hP]
  · intro i
    let R := fun y => (q.frame (F y)).R
    have hR : ‖D L R x‖ ≤ (B * alongCost P P) * ε := by
      have hR' : ∀ j, ‖partialD j (fun y => (q.frame y).R) p‖ ≤ P*ε := by
        intro j
        exact (h.dR j).trans (mul_le_mul_of_nonneg_left
          (by rw [sq]; exact mul_le_of_le_one_right he.le he₁) hP)
      refine (along_cut hF (sigma_le he₁ h) hd (hG.R.differentiableAt le_rfl) hR').trans ?_
      refine (mul_le_mul_of_nonneg_right b.lapse (by unfold alongCost; positivity)).trans_eq ?_
      unfold alongCost
      ring
    let Y := fun y => (c q (F y)).P
    have hRh := (hG.R.differentiableAt le_rfl).comp x hF.diff
    have hπ : DifferentiableAt ℝ Y x ∧ ‖D L Y x‖ ≤ P*(B*alongCost P P) :=
      projection_direction (F := F) he h hRh hR
    have hp : ‖Y x‖ ≤ pCost P :=
      ContinuousLinearMap.opNorm_le_bound _ (by unfold pCost; positivity)
        (projection_norm he h)
    have hv := ((HasD.eval (hh i) L).smul (HasD.eval hπ.1 L)).value
    change ‖D L (fun y => a y i • Y y) x‖ ≤ _
    rw [hv]
    refine (norm_add_le (D L (fun y => a y i) x • Y x) (a x i • D L Y x)).trans ((add_le_add
      (scalar_le (E := Mat) (b.slope i) hp) (scalar_le (E := Mat) (axis_small ha i) hπ.2)).trans ?_)
    change B * pCost P + 1 * (P * (B * alongCost P P)) ≤ cutCost P B H
    rw [one_mul]
    change materialProjectionCost P B ≤ _
    unfold cutCost
    linarith only [hB,h₀,h₂,hP]
  · refine (along_cut (f := G.fields.A) hF (sigma_le he₁ h) hd (hG.A.differentiableAt le_rfl) hH).trans ?_
    refine (mul_le_mul_of_nonneg_right b.lapse (by unfold alongCost; positivity)).trans ?_
    unfold cutCost
    linarith only [hB,h₀,h₁,hP]
  · intro i
    refine (drift_bound q cut ν p hG he₁ h (.y i) i).trans ?_
    unfold cutCost
    linarith only [hB,h₀,h₁,h₂]

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
