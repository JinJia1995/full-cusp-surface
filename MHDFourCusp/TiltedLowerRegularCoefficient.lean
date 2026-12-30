import MHDFourCusp.TiltedLowerBalance
import MHDFourCusp.LowerMatrixSeparation

/-! The two normal forms with no explicit spacing both keep a factor
of the normal image Mz. This includes the differentiated square form,
not just the derivative of B. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy
open Cusp
open LocalEnergy (Form)

namespace Regular
variable {f : Fields} {p : Point}

theorem square_form_derivative (h : Regular f p) (j : Dir) (z : State) :
    partialD j f.Q p z z =
      partialD j f.B p (f.M p z) z + f.A p (partialD j f.M p z) (f.M p z) := by
  have hQ := ((along_line (F := f.B) h.B j).hasDerivAt.clm_comp
    (along_line (F := f.M) h.M j).hasDerivAt).deriv
  have hQ' : partialD j f.Q p = (partialD j f.B p).comp (f.M p) +
      (f.B p).comp (partialD j f.M p) := by
    simpa only [Fields.Q,partialD,LocalEnergy.sliceDeriv,line_zero] using hQ
  rw [hQ']
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,Fields.B,Fields.A]
  exact congrArg (fun s : ℝ => partialD j f.B p (f.M p z) z + s) (normal_adj h.state _ _)

/-- The order-one term with the multiplier still has a normal-slot
factor and can therefore be paid by normal damping. -/
theorem square_form_derivative_bound (h : Regular f p) (j : Dir) (z : State)
    {A B M : ℝ} (hA : ‖f.A p‖ ≤ A) (hB : ‖partialD j f.B p‖ ≤ B)
    (hM : ‖partialD j f.M p‖ ≤ M) :
    |partialD j f.Q p z z| ≤ (B + A*M) * ‖f.M p z‖ * ‖z‖ := by
  rw [h.square_form_derivative]
  have h₁ := StripNorm.lower_form_abs hB (le_rfl : ‖f.M p z‖ ≤ ‖f.M p z‖)
    (le_rfl : ‖z‖ ≤ ‖z‖)
  have hMz : ‖partialD j f.M p z‖ ≤ M * ‖z‖ :=
    ((partialD j f.M p).le_opNorm z).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have h₂ := StripNorm.lower_form_abs hA hMz (le_rfl : ‖f.M p z‖ ≤ ‖f.M p z‖)
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Regular
end MHDFourCusp.MHD.PressureEnergy

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart Axis D db dy)
open PressureEnergy (partialD Graph Col totalDiv)
open Divergence (dt)
open Filter Topology
open scoped Topology
open PressureEnergy.Solution (graph)
open scoped ContDiff

/-- Bound the normal part of the new nonspacing remainder by the
same normal-image factor used in the lower-current damping. -/
theorem lower_regular_normal_bound (q : Chart) (cut : ℝ → ℝ) (ν : ℝ)
    (p : Point) (z : State) (h : Smooth q p)
    {K : Set Q} {G A B M : ℝ}
    (hSep : LowerMatrix.Separation q.e K G) (hK : state q p ∈ K)
    (hcut : DifferentiableAt ℝ cut (p (some 0))) :
    let f := (graph q cut ν).fields
    ‖f.A p‖ ≤ A → ‖partialD .a f.B p‖ ≤ B → ‖partialD .a f.M p‖ ≤ M →
    |partialD .a f.B p z z - f.m p * partialD .a f.Q p z z| ≤
      (G*B + |f.m p| *(B+A*M)) * ‖f.M p z‖ * ‖z‖ := by
  intro f hA hB hM
  have hB' := hSep.cross (state q p) hK (partialD .a f.B p) B hB
    (LowerMatrix.kernel (cut := cut) (ν := ν) h .a) z
  have hQ := (PressureEnergy.Solution.regular h.valid hcut ν).square_form_derivative_bound .a z
    hA hB hM
  change |partialD .a f.B p z z| ≤ G*B*‖f.M p z‖*‖z‖ at hB'
  change |partialD .a f.Q p z z| ≤ (B+A*M)*‖f.M p z‖*‖z‖ at hQ
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hB' (mul_le_mul_of_nonneg_left hQ (abs_nonneg _))).trans_eq (by ring)

/-- Absorb the spatial spacing costs against the actual lower time
mass while leaving its signed time derivative available for damping. -/
theorem lower_spatial_spacing_paid
    (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (C : ℝ) (hC : 0 ≤ C) (hg : 0 ≤ g x) :
    let F := affineClock t d₀ g
    let p := F x
    let J := G.fields.J ∘ F
    let j := G.fields.J p
    let a := fun i : Axis => t x * D (dy i) g x
    let σ := G.fields.σ p
    0 < j →
    G.fields.U p ∈ Ω →
    |G.fields.m p| * PressureEnergy.bound (G.fields.U p) (G.fields.K p) (G.fields.Λ p) ≤ 1/2 →
    (∀ i : Axis, |G.fields.U p (v i.succ)| + ConeSpeed.speed (G.fields.U p) ≤ 7/4) →
    (∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ)) →
    (∑ i, |a i| ≤ (1/4 : ℝ)) →
    |D db J x| ≤ C * Real.sqrt j →
    (∀ i : Axis, |D (dy i) J x| ≤ C * Real.sqrt j) →
    g x * (σ * D db J x * lowerSpacingMass G W p +
      ∑ i, D (dy i) J x * lowerSpacingSide G W p i) ≤
      (16 * g x * C * (2 * |σ| + 4) / Real.sqrt j) * affineLowerCurrent G W t d₀ g .t x := by
  intro F p J j a σ hj hstate hM hs hd ha hb hy
  let z := G.Z W p
  let A := G.fields.A p z z
  let Y := G.squareY W p
  let T := lowerTiltedMass G W p a
  have hA : 0 ≤ A := ConeSpeed.metric_nonneg hstate z
  have hY : 0 ≤ Y := by
    dsimp [Y,Graph.squareY]
    exact Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hstate _
  have hCoerc := lowerTiltedMass_coercive G W p a hstate hM hs hd ha
  have hT : A + Y ≤ 16 * T := by
    change (1/16 : ℝ) * (A+Y) ≤ T at hCoerc
    linarith only [hCoerc]
  have hmass : |lowerSpacingMass G W p| ≤ 2*(A+Y) := by
    have h₁ := PressureEnergy.coercive hstate hM z
    have h₂ : G.fields.mass p z z = metric (G.fields.U p) z (G.fields.test p z) := by
      rw [G.fields.mass_apply]
      exact metric_comm _ _ _
    change |G.fields.mass p z z+Y| ≤ _
    change (1/2 : ℝ)*A ≤ metric (G.fields.U p) z (G.fields.test p z) ∧
      metric (G.fields.U p) z (G.fields.test p z) ≤ (3/2 : ℝ)*A at h₁
    rw [h₂, abs_of_nonneg (add_nonneg ((mul_nonneg (by norm_num) hA).trans h₁.1) hY)]
    linarith only [h₁.2,hA,hY]
  have hside (i : Axis) : |lowerSpacingSide G W p i| ≤ 2*(A+Y) := by
    have hD : |G.fields.AD i p z z| ≤ (7/4 : ℝ)*A :=
      (ConeSpeed.symbol_bound i.succ hstate z).trans (mul_le_mul_of_nonneg_right (hs i) hA)
    have hdY : |G.d i p * Y| ≤ (7/4 : ℝ)*Y := by
      rw [abs_mul,abs_of_nonneg hY]
      exact mul_le_mul_of_nonneg_right (hd i) hY
    change |G.fields.AD i p z z-G.d i p*Y| ≤ _
    linarith only [abs_sub (G.fields.AD i p z z) (G.d i p*Y),hD,hdY,hA,hY]
  let R := C * Real.sqrt j
  have hR : 0 ≤ R := mul_nonneg hC (Real.sqrt_nonneg _)
  have hnormal : σ * D db J x * lowerSpacingMass G W p ≤ R * (2 * |σ| * (A+Y)) := by
    calc
      _ ≤ |σ * D db J x * lowerSpacingMass G W p| := le_abs_self _
      _ = |D db J x| * (|σ| * |lowerSpacingMass G W p|) := by simp only [abs_mul]; ring
      _ ≤ R * (|σ| * (2*(A+Y))) :=
        mul_le_mul hb (mul_le_mul_of_nonneg_left hmass (abs_nonneg _)) (by positivity) hR
      _ = _ := by ring
  have htrans (i : Axis) : D (dy i) J x * lowerSpacingSide G W p i ≤ R * (2*(A+Y)) := by
    calc
      _ ≤ |D (dy i) J x * lowerSpacingSide G W p i| := le_abs_self _
      _ = |D (dy i) J x| * |lowerSpacingSide G W p i| := abs_mul _ _
      _ ≤ _ := mul_le_mul (hy i) (hside i) (abs_nonneg _) hR
  have hcurrent : affineLowerCurrent G W t d₀ g .t x = j*T :=
    affineLowerCurrent_time G W t d₀ g x
  have hsq : j / Real.sqrt j = Real.sqrt j :=
    (div_eq_iff (Real.sqrt_pos.mpr hj).ne').mpr (Real.mul_self_sqrt hj.le).symm
  rw [hcurrent,Fin.sum_univ_two]
  calc
    _ ≤ g x * (R * (2 * |σ| * (A+Y)) + (R * (2*(A+Y)) + R * (2*(A+Y)))) :=
      mul_le_mul_of_nonneg_left (add_le_add hnormal (add_le_add (htrans 0) (htrans 1))) hg
    _ = g x * R * ((2 * |σ| + 4)*(A+Y)) := by ring
    _ ≤ g x * R * ((2 * |σ| + 4)*(16*T)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hT (by positivity)) (mul_nonneg hg hR)
    _ = (16 * g x * C * (2 * |σ| + 4)) * (j / Real.sqrt j) * T := by
      rw [hsq]
      unfold R
      ring
    _ = _ := by ring

/-- The spatial spacing products are paid without removing either signed term. -/
theorem entrance_lower_signed_rate_reassembled
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν C : ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (h : Smooth q (affineClock t d₀ g x))
    (hg₀ : 0 ≤ g x) (hC : 0 ≤ C) :
    let F := affineClock t d₀ g
    let p := F x
    let J := q.J ∘ F
    let a := fun i : Axis => t x * D (dy i) g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    G.FrameC1 p → Graph.ColumnC1 W p →
    |D db J x| ≤ C * Real.sqrt (q.J p) →
    (∀ i : Axis, |D (dy i) J x| ≤ C * Real.sqrt (q.J p)) →
    |G.fields.m p| * PressureEnergy.bound (G.fields.U p) (G.fields.K p) (G.fields.Λ p) ≤ 1/2 →
    (∀ i : Axis, |G.fields.U p (v i.succ)| + ConeSpeed.speed (G.fields.U p) ≤ 7/4) →
    (∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ)) →
    (∑ i, |a i| ≤ (1/4 : ℝ)) →
    totalDiv (affineLowerCurrent G W t d₀ g) x +
      g x * (G.fields.m' p * G.squareM W p) - D dt J x * lowerTiltedMass G W p a ≤
      (16 * g x * C * (2*|G.fields.σ p| +4) / Real.sqrt (q.J p)) *
        affineLowerCurrent G W t d₀ g .t x + g x * lowerRemaining G W p := by
  intro F p J a G W hG hW hJb hJy hM hSpeed hd hSlope
  rw [entrance_lower_signed_balance q t d₀ g cut ν x α ht hb hy hg h0 hgb h hG hW]
  have hh := lower_spatial_spacing_paid G W t d₀ g x C hC hg₀
    h.valid.positive h.valid.ambient hM hSpeed hd hSlope hJb hJy
  exact add_le_add_right hh _

end MHDFourCusp.MHD.PressureWord.Top
