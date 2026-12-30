import MHDFourCusp.TiltedMaterialSpacing

/-!
# The part of the regular forms with a factor J

Differentiation of the multiplier in the normal direction produces
ν₀/ε. It occurs with the physical drift σ. The bound for σ is used
before estimating this term, so no inverse amplitude enters the result.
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

open PressureEnergy (along_line line line_zero)
open LocalEnergy (Form)

/-- Bounds on the physical metric, before composition with the cut. -/
def MetricDerivative (G : Graph) (p : Point) (H : ℝ) :=
  ∀ j, ‖partialD j G.fields.A p‖ ≤ H

def regularJ (f : Fields) (p : Point) : Form State :=
  partialD .t f.mass p + f.σ p • partialD .a f.mass p +
    partialD .a f.σ p • f.mass p + ∑ i : Axis, partialD (.y i) (f.AD i) p

def formCost (A P H : ℝ) := H * P + A * P

def regularJCost (A P H ν₀ : ℝ) :=
  (H + formCost A P H) + (P * (H + formCost A P H) + P * ν₀ * (A * P)) +
    P * (A + A * P) + 2 * formCost A P H

theorem apply_comp_derivative {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : Point → F →L[ℝ] H} {B : Point → E →L[ℝ] F}
    {A' : F →L[ℝ] H} {B' : E →L[ℝ] F} {x e : Point}
    (ha : HasD x e A A') (hb : HasD x e B B') :
    HasD x e (fun y => (A y).comp (B y)) (A'.comp (B x) + (A x).comp B') := by
  have hs := HasD.eval (ha.diff.clm_comp hb.diff) e
  refine hs.change ?_
  apply ContinuousLinearMap.ext
  intro w
  have h := (hs.apply (HasD.const x e w)).unique (ha.apply (hb.apply (HasD.const x e w)))
  simpa only [map_zero,add_zero,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply] using h

theorem partial_comp_form {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Point} (j : PressureEnergy.Dir)
    {A : Point → E →L[ℝ] F} {M : Point → E →L[ℝ] E}
    (hA : DifferentiableAt ℝ A p) (hM : DifferentiableAt ℝ M p) :
    partialD j (fun x => (A x).comp (M x)) p =
      (partialD j A p).comp (M p) + (A p).comp (partialD j M p) := by
  have h := apply_comp_derivative (HasD.eval hA (vec j)) (HasD.eval hM (vec j))
  rw [PressureEnergy.partial_eq h.diff,PressureEnergy.partial_eq hA,PressureEnergy.partial_eq hM]
  exact h.value

theorem partial_comp_bound {p : Point} (j : PressureEnergy.Dir)
    {a : Point → Form State} {b : Point → PressureEnergy.Mat} {A P H : ℝ}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hA : ‖a p‖ ≤ A) (hP : ‖b p‖ ≤ P) (hH : ‖partialD j a p‖ ≤ H)
    (hB : ‖partialD j b p‖ ≤ P) :
    ‖partialD j (fun x => (a x).comp (b x)) p‖ ≤ formCost A P H := by
  rw [partial_comp_form j ha hb]
  exact (norm_add_le ((partialD j a p).comp (b p)) ((a p).comp (partialD j b p))).trans
    (add_le_add (compose_bound hH hP) (compose_bound hA hB))

theorem multiplier_derivatives {G : Graph} {p : Point} (h : G.FrameC1 p) :
    let f := G.fields
    partialD .t f.m p = 0 ∧ partialD .a f.m p = f.m' p := by
  intro f
  constructor
  · have h₀ (r : ℝ) : line p .t r (some 0) = p (some 0) := by
      simp [line, vec, Cartesian.e]
    simp only [partialD, LocalEnergy.sliceDeriv, Fields.m, h₀, deriv_const]
  · have hc : HasDerivAt (fun b => f.cut (p (some 0) + b)) (deriv f.cut (p (some 0))) 0 := by
      simpa using (h.cutoff.differentiableAt le_rfl).hasDerivAt.comp_of_eq (0:ℝ)
        ((hasDerivAt_id' (0:ℝ)).const_add (p (some 0))) (by simp)
    have hh := (hc.const_mul f.ν).deriv
    simpa only [partialD, LocalEnergy.sliceDeriv, Fields.m, Fields.m',
      line, vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cartesian.e,
      Pi.single_eq_same, mul_one] using hh

theorem partial_sub_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : PressureEnergy.Dir) {p : Point} {a b : Point → E} {r : Point → ℝ}
    (ha : DifferentiableAt ℝ a p) (hr : DifferentiableAt ℝ r p) (hb : DifferentiableAt ℝ b p) :
    partialD j (fun y => a y - r y • b y) p =
      partialD j a p - (r p • partialD j b p + partialD j r p • b p) := by
  have hd := (HasD.eval (f := a) ha (vec j)).sub
    ((HasD.eval (f := r) hr (vec j)).smul (HasD.eval (f := b) hb (vec j)))
  rw [PressureEnergy.partial_eq hd.diff,PressureEnergy.partial_eq ha,
    PressureEnergy.partial_eq hr,PressureEnergy.partial_eq hb]
  exact hd.value.trans (congrArg (D (vec j) a p - ·) (add_comm _ _))

theorem mass_derivative {G : Graph} {p : Point} (h : G.FrameC1 p)
    (j : PressureEnergy.Dir) :
    let f := G.fields
    partialD j f.mass p =
      partialD j f.A p - (f.m p • partialD j f.B p + partialD j f.m p • f.B p) := by
  intro f
  exact partial_sub_smul j (a := f.A) (r := f.m) (b := f.B)
    (h.A.differentiableAt le_rfl) (h.m.differentiableAt le_rfl) (h.B.differentiableAt le_rfl)

private theorem mass_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E} {A B C m r : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hc : ‖c‖ ≤ C) (hm : |m| ≤ 1) :
    ‖a - (m • b + r • c)‖ ≤ A + B + |r| * C := by
  rw [add_assoc]
  refine (norm_sub_le _ _).trans (add_le_add ha ((norm_add_le _ _).trans ?_))
  exact add_le_add ((scalar_le hm hb).trans_eq (one_mul _)) (scalar_le le_rfl hc)

theorem mass_derivative_bound {G : Graph} {p : Point} {A P H : ℝ}
    (h : G.FrameC1 p) (j : PressureEnergy.Dir) :
    let f := G.fields
    ‖f.A p‖ ≤ A → ‖f.M p‖ ≤ P → ‖partialD j f.A p‖ ≤ H →
    ‖partialD j f.M p‖ ≤ P → |f.m p| ≤ 1 →
    ‖partialD j f.mass p‖ ≤ H + formCost A P H + |partialD j f.m p| * (A * P) := by
  intro f hA hP hH hM hm
  have hB : ‖partialD j f.B p‖ ≤ formCost A P H :=
    partial_comp_bound (a := f.A) (b := f.M) j (h.A.differentiableAt le_rfl) (h.M.differentiableAt le_rfl)
      hA hP hH hM
  have hC : ‖f.B p‖ ≤ A*P := compose_bound hA hP
  rw [mass_derivative h]
  exact mass_norm (E := Form State) (r := partialD j f.m p) hH hB hC hm

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m ε P A B K : ℝ}

theorem TransportData.partial_M (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (j : PressureEnergy.Dir) :
    ‖partialD j (base q).fields.M (affineClock t d₀ g x)‖ ≤ P :=
  (d.coeff.dM j).trans (mul_le_of_le_one_right (zero_le_one.trans d.coeff.one) d.small)

theorem sum_axis_bound {E : Type} [NormedAddCommGroup E] (v : Axis → E) {k : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ k) : ‖∑ i, v i‖ ≤ 2 * k := by
  rw [Fin.sum_univ_two,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hv 0) (hv 1))

theorem add4_bound {E : Type} [NormedAddCommGroup E] {a b c d : E} {a₀ b₀ c₀ d₀ : ℝ}
    (ha : ‖a‖ ≤ a₀) (hb : ‖b‖ ≤ b₀) (hc : ‖c‖ ≤ c₀) (hd : ‖d‖ ≤ d₀) :
    ‖a + b + c + d‖ ≤ a₀ + b₀ + c₀ + d₀ :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)) hd)

theorem TransportData.regularJ_bound (d : TransportData q t d₀ g cut ν x m ε P A B K)
    {H ν₀ : ℝ} (hν : 0 ≤ ν₀) :
    let G := PressureEnergy.Solution.graph q cut ν
    let p := affineClock t d₀ g x
    let f := G.fields
    MetricDerivative G p H → |f.m p| ≤ 1 → f.m' p = ν₀ / ε →
    ‖regularJ f p‖ ≤ regularJCost A P H ν₀ := by
  intro G p f hH hm hν'
  have hP := zero_le_one.trans d.coeff.one
  have hA : ‖f.A p‖ ≤ A := d.metric
  have hA₀ := (norm_nonneg (f.A p)).trans hA
  have hH₀ : 0 ≤ H := (norm_nonneg (partialD .a f.A p)).trans (hH .a)
  have hk : 0 ≤ H + formCost A P H := by unfold formCost; positivity
  have hM : ‖f.M p‖ ≤ P := d.coeff.M
  obtain ⟨h₀,h₁⟩ := multiplier_derivatives d.frame
  have ht : ‖partialD .t f.mass p‖ ≤ H + formCost A P H := by
    have h := mass_derivative_bound d.frame .t hA hM (hH .t) (d.partial_M .t) hm
    rw [h₀,abs_zero,zero_mul,add_zero] at h
    exact h
  have ha : ‖f.σ p • partialD .a f.mass p‖ ≤
      P * (H + formCost A P H) + P * ν₀ * (A * P) := by
    have he := d.positive
    have h := mass_derivative_bound d.frame .a hA hM (hH .a) (d.partial_M .a) hm
    rw [h₁, hν', abs_of_nonneg (div_nonneg hν he.le)] at h
    refine (scalar_le (E := Form State) d.coeff.sigma h).trans ?_
    rw [mul_add]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hP d.small) hk
    · rw [← mul_assoc, mul_assoc P, mul_div_cancel₀ _ he.ne']
  have hσ : ‖partialD .a f.σ p • f.mass p‖ ≤ P * (A + A * P) :=
    scalar_le (E := Form State) ((d.coeff.dSigma .a).trans (mul_le_of_le_one_right hP d.small))
      (mass_bound hA hM hm)
  have hy (i : Axis) : ‖partialD (.y i) (f.AD i) p‖ ≤ formCost A P H :=
    partial_comp_bound (a := f.A) (b := f.D i) (.y i) (d.frame.A.differentiableAt le_rfl)
      ((d.frame.D i).differentiableAt le_rfl) hA (d.coeff.D i) (hH (.y i))
      ((d.coeff.dD (.y i) i).trans (mul_le_of_le_one_right hP d.small))
  have hs : ‖∑ i : Axis, partialD (.y i) (f.AD i) p‖ ≤ 2 * formCost A P H :=
    sum_axis_bound (E := Form State) (fun i => partialD (.y i) (f.AD i) p) hy
  exact add4_bound (E := Form State) ht ha hσ hs

theorem TransportData.regularJ_work (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length ≤ N)
    {H ν₀ : ℝ} (hν : 0 ≤ ν₀) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let Z := G.Z (entranceWordColumn q t d₀ g α) p
    let u := m ^ power α
    let S := pulledScaledSize q F ε N m x
    MetricDerivative G p H → |f.m p| ≤ 1 → f.m' p = ν₀ / ε →
    u^2 * |g x * f.J p * regularJ f p Z Z| ≤
      B * regularJCost A P H ν₀ * (zCost P * S)^2 := by
  intro G F p f Z u S hH hm hν'
  have hj : 0 ≤ f.J p := d.weight.le.trans d.spacing
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos d.weight _).le
  have hZ := (entrance_column q t d₀ g cut ν x α N d.positive.le d.small
    d.weight d.tm d.inv d.coeff hα hN hj d.upper).2.2
  have h : |g x * f.J p| ≤ B * f.J p := by
    rw [abs_mul, abs_of_nonneg hj]
    exact mul_le_mul_of_nonneg_right d.bound.lapse hj
  exact weighted_diagonal hj hu d.bound.nonneg h (d.regularJ_bound hν hH hm hν') hZ

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
