import MHDFourCusp.TiltedMaterialRegular
import MHDFourCusp.LowerMatrixSeparation

/-!
# Normal terms in the material background

The derivative of the normal form is tested on the normalized
eigenvector. Its two powers of ε cancel from the kernel condition.
Every term outside J then has at least one factor of the normal
image. This includes both derivatives in the correction of the flux.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

open LocalEnergy (Form)
open PressureEnergy (line line_zero along_line)

def correctionWork (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) : ℝ :=
  let F := affineClock t d₀ g
  let p := F x
  let f := G.fields
  let z := G.Z W p
  let v := f.M p z
  let C := lowerCorrectionForm G t d₀ g
  g x * f.m p * (2 * C x v (D db (f.M ∘ F) x z) + D db C x v v)

def normalWork (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) : ℝ :=
  let p := affineClock t d₀ g x
  let f := G.fields
  let z := G.Z W p
  g x * (partialD .a f.B p z z - f.m p * partialD .a f.Q p z z) -
    correctionWork G W t d₀ g x

def normalCost (A P H R C : ℝ) :=
  R * formCost A P H + (formCost A P H + A*P) + 3*C*P

/-- The two bounds are on the form itself, independently of the word.
Only its normal derivative is used. -/
structure CorrectionBounds (G : Graph) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (C : ℝ) : Prop where
  value : ‖lowerCorrectionForm G t d₀ g x‖ ≤ C
  normal : ‖D db (lowerCorrectionForm G t d₀ g) x‖ ≤ C

theorem form_pair {A : Form State} {B : ℝ} (h : ‖A‖ ≤ B) (v w : State) :
    |A v w| ≤ B * ‖v‖ * ‖w‖ := by
  have h₀ := A.le_opNorm₂ v w
  rw [Real.norm_eq_abs] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _))

/-- This kernel identity needs only first derivatives of the actual
frame. In particular no differentiated inverse matrix occurs here. -/
theorem normal_kernel {q : Chart} {p : Point} {cut : ℝ → ℝ} {ν : ℝ} (hv : q.Valid p)
    (hG : (PressureEnergy.Solution.graph q cut ν).FrameC1 p) :
    let G := PressureEnergy.Solution.graph q cut ν
    partialD .a G.fields.B p (G.c p).R (G.c p).R = 0 := by
  intro G
  let f := G.fields
  let r := fun y => (q.frame y).R
  have hr : DifferentiableAt ℝ r p := (hv.R_D 0).diff
  have hf : DifferentiableAt ℝ f.B p := hG.B.differentiableAt le_rfl
  have hs (z w : State) : f.B p z w = f.B p w z :=
    (PressureEnergy.normal_adj hG.state _ _).trans (metric_comm _ _ _)
  have he : ∀ᶠ y in 𝓝 p, f.M y (r y) = 0 :=
    (hv.args_D 0).diff.continuousAt.tendsto.eventually hv.eigen.eigen
  have hb : ∀ᶠ y in 𝓝 p, ∀ w, f.B y (r y) w = 0 := by
    filter_upwards [he] with y hy w
    change f.A y (f.M y (r y)) w = 0
    rw [hy,map_zero]
    rfl
  have hz : (fun s => f.B (line p .a s) (r (line p .a s)) (r (line p .a s))) =ᶠ[𝓝 0]
      fun _ => (0:ℝ) := by
    have ht : Tendsto (line p .a) (𝓝 0) (𝓝 p) := by
      simpa using (show Continuous (line p .a) by unfold line; fun_prop).continuousAt
        (x := (0:ℝ)) |>.tendsto
    exact (ht.eventually hb).mono (fun _ hs => hs _)
  have hm := LocalEnergy.slice_rule p (line p) .a r f.B (line_zero _ _)
    (along_line hr _) (along_line (F := f.B) (E := Form State) hf .a) hs
  rw [hb.self_of_nhds, mul_zero, zero_add] at hm
  exact hm.symm.trans (hz.deriv_eq.trans (deriv_const _ _))

theorem normalized_cross {q : Chart} {p : Point} {ε R H : ℝ} {e : Eigen} {K : Set Q}
    (he : 0 < ε) (heq : q.e = e.scaled ε)
    (hsep : LowerMatrix.Separation e K R)
    (hK : LowerMatrix.normalized ε (state q p) ∈ K)
    (hreg : (symbols e).RegularAt (LowerMatrix.normalized ε (state q p)))
    {B : Form State} (hB : ‖B‖ ≤ H) (hz : B (c q p).R (c q p).R = 0) (z : State) :
    |B z z| ≤ R * H * ‖(c q p).M z‖ * ‖z‖ := by
  let u := LowerMatrix.normalized ε (state q p)
  let b := (symbols e).coeff u
  rw [SmallDensity.chart_coeff he.ne' heq hreg] at hz ⊢
  have hh : B b.R b.R = 0 := by
    change B (ε • b.R) (ε • b.R) = 0 at hz
    simpa only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      mul_eq_zero, he.ne', false_or] using hz
  exact hsep.cross u hK B H hB hh z

theorem square_derivative_bound {G : Graph} {p : Point} {A P X : ℝ}
    (h : G.FrameC1 p) (z : State) :
    let f := G.fields
    ‖f.A p‖ ≤ A → ‖partialD .a f.M p‖ ≤ P → ‖partialD .a f.B p‖ ≤ X →
    |partialD .a f.Q p z z| ≤ (X + A*P) * ‖f.M p z‖ * ‖z‖ := by
  intro f hA hM hB
  have hA₀ := (norm_nonneg (f.A p)).trans hA
  have hQ : partialD .a f.Q p =
      (partialD .a f.B p).comp (f.M p) + (f.B p).comp (partialD .a f.M p) :=
    partial_comp_form .a (h.B.differentiableAt le_rfl) (h.M.differentiableAt le_rfl)
  have hval : partialD .a f.Q p z z = partialD .a f.B p (f.M p z) z +
      f.A p (partialD .a f.M p z) (f.M p z) := by
    rw [hQ]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, Fields.B, Fields.A]
    exact congrArg (fun s : ℝ => partialD .a f.B p (f.M p z) z + s)
      (PressureEnergy.normal_adj h.state _ _)
  rw [hval]
  have h₂ := (form_pair hA (partialD .a f.M p z) (f.M p z)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (apply_le hM (le_refl ‖z‖)) hA₀) (norm_nonneg _))
  refine (abs_add_le _ _).trans ((add_le_add (form_pair hB (f.M p z) z) h₂).trans_eq ?_)
  ring

theorem correction_pair {C C' : Form State} {M M' : PressureEnergy.Mat} {H P : ℝ}
    (hC : ‖C‖ ≤ H) (hC' : ‖C'‖ ≤ H) (hM : ‖M‖ ≤ P) (hM' : ‖M'‖ ≤ P)
    (z : State) :
    |2 * C (M z) (M' z) + C' (M z) (M z)| ≤ 3 * H * P * ‖M z‖ * ‖z‖ := by
  have hH := (norm_nonneg C).trans hC
  have hp : 0 ≤ H * ‖M z‖ := by positivity
  have h₁ := (form_pair hC (M z) (M' z)).trans
    (mul_le_mul_of_nonneg_left (apply_le hM' (le_refl ‖z‖)) hp)
  have h₂ := (form_pair hC' (M z) (M z)).trans
    (mul_le_mul_of_nonneg_left (apply_le hM (le_refl ‖z‖)) hp)
  apply (abs_add_le _ _).trans
  rw [abs_mul 2, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h₁,h₂]

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m ε P A B K : ℝ}

theorem TransportData.normal_M (d : TransportData q t d₀ g cut ν x m ε P A B K) :
    let f := (PressureEnergy.Solution.graph q cut ν).fields
    ‖D db (f.M ∘ affineClock t d₀ g) x‖ ≤ P := by
  intro f
  let F := affineClock t d₀ g
  let p := F x
  have hF : HasD x db F db := by
    simpa only [F,affineClock,d.normal,mul_zero,zero_smul,add_zero] using
      (PressureRows.clockChange_side t dt g x db
        (d.diff.differentiableAt (by decide)) d.nm).add (HasD.const x db d₀)
  have hM : DifferentiableAt ℝ f.M p := d.frame.M.differentiableAt le_rfl
  have h : D db (f.M ∘ F) x = partialD .a f.M p :=
    ((HasD.eval hM db).comp hF).value.trans (PressureEnergy.partial_eq hM .a).symm
  exact h.symm ▸ (show ‖partialD .a f.M p‖ ≤ P from d.partial_M .a)

theorem TransportData.normal_bound (d : TransportData q t d₀ g cut ν x m ε P A B K)
    {e : Eigen} {R H C : ℝ} {U : Set Q} (W : Point → Col)
    (heq : q.e = e.scaled ε) (hsep : LowerMatrix.Separation e U R)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ U)
    (hreg : (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g x)))) :
    let G := PressureEnergy.Solution.graph q cut ν
    let p := affineClock t d₀ g x
    let f := G.fields
    let z := G.Z W p
    MetricDerivative G p H → CorrectionBounds G t d₀ g x C → |f.m p| ≤ 1 →
    |normalWork G W t d₀ g x| ≤ |g x| * (normalCost A P H R C * ‖f.M p z‖ * ‖z‖) := by
  intro G p f z hH hC hm
  have hB : ‖partialD .a f.B p‖ ≤ formCost A P H :=
    partial_comp_bound .a (d.frame.A.differentiableAt le_rfl)
      (d.frame.M.differentiableAt le_rfl) d.metric d.coeff.M (hH .a) (d.partial_M .a)
  have h₁ : |partialD .a f.B p z z| ≤ R * formCost A P H * ‖f.M p z‖ * ‖z‖ :=
    normalized_cross d.positive heq hsep hK hreg hB
      (normal_kernel d.valid.self_of_nhds d.frame) z
  have h₂ := square_derivative_bound d.frame z d.metric (d.partial_M .a) hB
  have h₃ := correction_pair hC.value hC.normal d.coeff.M d.normal_M z
  let D := lowerCorrectionForm G t d₀ g
  let v := f.M p z
  let Y := 2 * D x v (PressureRows.D db (f.M ∘ affineClock t d₀ g) x z) + PressureRows.D db D x v v
  have h₄ : |f.m p * partialD .a f.Q p z z| ≤ (formCost A P H + A*P) * ‖v‖ * ‖z‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans h₂
  have h₅ : |f.m p * Y| ≤ 3*C*P*‖v‖*‖z‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans h₃
  change |g x * (partialD .a f.B p z z - f.m p * partialD .a f.Q p z z) -
    g x * f.m p * Y| ≤ _
  rw [mul_assoc (g x) (f.m p), ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add h₁ h₄)) h₅).trans_eq ?_)
  unfold v normalCost
  ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
