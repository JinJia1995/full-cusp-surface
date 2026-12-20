import ColumnFlux

/-!
# Divergence of the transverse column energy at the lower orders

The coordinate curves are parametrized by displacement from the common
point. The three scalar flux coefficients are J, Jσ and −Jdⱼ. We
differentiate them separately from the symmetrizer and both copies of Y.
This gives the scalar compression, the material derivative of the form
and the pairing with the transport equation in Section 10.
-/

namespace Cusp.TransportFlux

open Column Column.Dir LocalEnergy
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only the derivatives that occur in a flux are required. In
particular σ is differentiated along the label and dᵢ along yᵢ. -/
structure Frame (c : Coeff ι E) (b : Dir ι → Curve ι E)
    (A : Form E) (S : Dir ι → ℝ → Form E) : Prop where
  coeff : ∀ ν, (b ν).coeff 0 = c
  center : ∀ ν, S ν 0 = A
  symm : ∀ v w, A v w = A w v
  form : ∀ ν, DifferentiableAt ℝ (S ν) 0
  spacing : ∀ ν, DifferentiableAt ℝ (fun r => ((b ν).coeff r).J) 0
  speed : DifferentiableAt ℝ (fun r => ((b a).coeff r).σ) 0
  drift : ∀ i, DifferentiableAt ℝ (fun r => ((b (y i)).coeff r).d i) 0

/-- The sign of the transverse transport is built into its flux. -/
def scalar (b : Dir ι → Curve ι E) : Dir ι → ℝ → ℝ
  | t => fun r => ((b t).coeff r).J
  | a => fun r => ((b a).coeff r).J * ((b a).coeff r).σ
  | y i => fun r => -(((b (y i)).coeff r).J * ((b (y i)).coeff r).d i)

def dJ (b : Dir ι → Curve ι E) (ν : Dir ι) :=
  deriv (fun r => ((b ν).coeff r).J) 0

def dσ (b : Dir ι → Curve ι E) :=
  deriv (fun r => ((b a).coeff r).σ) 0

def dd (b : Dir ι → Curve ι E) (i : ι) :=
  deriv (fun r => ((b (y i)).coeff r).d i) 0

variable {c : Coeff ι E} {b : Dir ι → Curve ι E} {A : Form E}
  {S : Dir ι → ℝ → Form E}

theorem Frame.scalar_diff (hs : Frame c b A S) (ν : Dir ι) :
    DifferentiableAt ℝ (scalar b ν) 0 := by
  cases ν with
  | t => exact hs.spacing t
  | a => exact (hs.spacing a).mul hs.speed
  | y i => exact ((hs.spacing (y i)).mul (hs.drift i)).neg

variable [Fintype ι]

def dy (b : Dir ι → Curve ι E) := ColumnFlux.divergence (scalar b)

/-- Both terms of each product are retained. In particular the spatial
derivatives of the full spacing appear inside D₀J. -/
theorem Frame.dy_eq (hs : Frame c b A S) :
    dy b = c.D₀ (dJ b) + c.J * dσ b - c.J * ∑ i, dd b i := by
  have ha : deriv (scalar b a) 0 = dJ b a * c.σ + c.J * dσ b := by
    have he := ((hs.spacing a).hasDerivAt.mul hs.speed.hasDerivAt).deriv
    rw [hs.coeff] at he
    exact he
  have hy (i : ι) : deriv (scalar b (y i)) 0 = -(c.d i * dJ b (y i) + c.J * dd b i) := by
    have he := (((hs.spacing (y i)).hasDerivAt.mul (hs.drift i).hasDerivAt).neg).deriv
    rw [hs.coeff] at he
    rw [mul_comm (c.d i)]
    exact he
  have ht : deriv (scalar b t) 0 = dJ b t := rfl
  simp only [dy, ColumnFlux.divergence, ht, ha, hy, Coeff.D₀, Coeff.along, smul_eq_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Insert the spacing equation D₀J + Jσₐ = L[R] + JL[V].
The derivatives dᵢ ∂ᵢJ have already cancelled. -/
theorem Frame.compression (hs : Frame c b A S) {L : E →L[ℝ] ℝ}
    (hJ : c.D₀ (dJ b) + c.J * dσ b = L (c.R + c.J • c.V)) :
    dy b = L c.R + c.J * (L c.V - ∑ i, dd b i) := by
  rw [hs.dy_eq, hJ, map_add, map_smul, smul_eq_mul, mul_sub, add_sub_assoc]

/-- Apply the scalar fluxes to any family of functions with one common
value q. The derivatives of the second factor combine to J D₀. -/
theorem Frame.product (hs : Frame c b A S) {F : Dir ι → ℝ → ℝ}
    {q : ℝ} {p : Dir ι → ℝ} (hq : ∀ ν, F ν 0 = q)
    (hd : ∀ ν, HasDerivAt (F ν) (p ν) 0) :
    ColumnFlux.divergence (fun ν r => scalar b ν r * F ν r) =
      dy b * q + c.J * c.D₀ p := by
  have he (ν : Dir ι) : deriv (fun r => scalar b ν r * F ν r) 0 =
      deriv (scalar b ν) 0 * q + scalar b ν 0 * p ν := by
    rw [← hq ν]
    exact ((hs.scalar_diff ν).hasDerivAt.mul (hd ν)).deriv
  have hw : scalar b t 0 * p t + scalar b a 0 * p a +
      (∑ i, scalar b (y i) 0 * p (y i)) = c.J * c.D₀ p := by
    simp only [scalar, hs.coeff, Coeff.D₀, Coeff.along, smul_eq_mul, neg_mul, mul_assoc,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [← hw]
  simp only [ColumnFlux.divergence, dy, he, Finset.sum_add_distrib, ← Finset.sum_mul, add_mul]
  ring

def square (c : Coeff ι E) (u : Data ι E) (A : Form E) :=
  ∑ i, A (c.Y u i) (c.Y u i)

def squares (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E) (ν : Dir ι) (r : ℝ) :=
  ∑ i, S ν r ((b ν).Y i r) ((b ν).Y i r)

def flux (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E) (ν : Dir ι) (r : ℝ) :=
  scalar b ν r * squares b S ν r

/-- Only derivatives of the form occur here. The factor J is explicit. -/
def error (c : Coeff ι E) (u : Data ι E) (S : Dir ι → ℝ → Form E) :=
  c.J * ∑ i, (c.D₀ (fun ν => deriv (S ν) 0)) (c.Y u i) (c.Y u i)

def paired (c : Coeff ι E) (u : Data ι E) (A : Form E) (F : ι → E) :=
  2 * c.J * ∑ i, A (c.Y u i) (F i)

def material (c : Coeff ι E) (b : Dir ι → Curve ι E) (i : ι) :=
  c.D₀ (fun ν => deriv ((b ν).Y i) 0)

def source (c : Coeff ι E) (u : Data ι E) (e : Errors ι E) (δ : Dir ι → Change ι E)
    (b : Dir ι → Curve ι E) (i : ι) :=
  -c.P (deriv (b (y i)).Z 0) + c.ehat e i + c.P (c.T u (δ (y i))) -
    u.k i • c.D₀ (fun ν => deriv (fun r => ((b ν).coeff r).V) 0)

variable {u : Data ι E} {x : Dir ι → Data ι E} {δ : Dir ι → Change ι E}
  {e : Errors ι E}

section Curves

variable (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν)) (hs : Frame c b A S)
include hb hs

theorem center (ν : Dir ι) : squares b S ν 0 = square c u A := by
  simp only [squares, square, Curve.Y, hs.center, (hb ν).coeff, (hb ν).data]

theorem density : flux b S t 0 = c.J * square c u A := by
  simp only [flux, center hb hs, scalar, hs.coeff]

set_option maxHeartbeats 1400000 in
/-- Differentiate each actual quadratic form along one coordinate line. -/
theorem squares_deriv (ν : Dir ι) :
    HasDerivAt (squares b S ν)
      (∑ i, (2 * A (c.Y u i) (deriv ((b ν).Y i) 0) +
        deriv (S ν) 0 (c.Y u i) (c.Y u i))) 0 := by
  refine HasDerivAt.sum (u := Finset.univ)
    (A := fun i r => S ν r ((b ν).Y i r) ((b ν).Y i r))
    (A' := fun i => 2 * A (c.Y u i) (deriv ((b ν).Y i) 0) +
      deriv (S ν) 0 (c.Y u i) (c.Y u i)) ?_
  intro i _
  have hsym : ∀ v w, S ν 0 v w = S ν 0 w v := by
    rw [hs.center]
    exact hs.symm
  have hy : (b ν).Y i 0 = c.Y u i := by rw [Curve.Y, (hb ν).coeff, (hb ν).data]
  have hd := LocalEnergy.quadratic_rule (V := E) (A := S ν) (H := (b ν).Y i)
    (r := 0) (A' := deriv (S ν) 0) (H' := deriv ((b ν).Y i) 0)
    (DifferentiableAt.hasDerivAt (f := S ν) (hs.form ν))
    ((hb ν).derivY i).differentiableAt.hasDerivAt hsym
  rw [hs.center, hy] at hd
  exact hd

theorem flux_diff (ν : Dir ι) : DifferentiableAt ℝ (flux b S ν) 0 :=
  (hs.scalar_diff ν).mul (squares_deriv hb hs ν).differentiableAt

end Curves

/-- The derivative of the form and the derivative of the column are
separate linear terms after the product rule. -/
theorem material_rule (c : Coeff ι E) (A : Form E) (v : E)
    (f : Dir ι → E) (B : Dir ι → Form E) :
    c.D₀ (fun ν => 2 * A v (f ν) + B ν v v) =
      2 * A v (c.D₀ f) + c.D₀ B v v := by
  rw [c.D₀_add (fun ν => 2 * A v (f ν)) (fun ν => B ν v v)]
  congr 1
  · simp only [Coeff.D₀, Coeff.along, smul_eq_mul, map_sub, map_add, map_smul, map_sum]
    rw [show (∑ i, c.d i * (2 * A v (f (y i)))) = 2 * ∑ i, c.d i * A v (f (y i)) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    ring
  · simp only [Coeff.D₀, Coeff.along, smul_eq_mul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]

/-- The divergence identity before using the equation for the Y columns. -/
theorem identity (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν)) (hs : Frame c b A S) :
    ColumnFlux.divergence (flux b S) =
      dy b * square c u A + error c u S + paired c u A (material c b) := by
  have hd := hs.product (center hb hs) (squares_deriv hb hs)
  unfold flux
  rw [hd, c.D₀_sum (fun i ν => 2 * A (c.Y u i) (deriv ((b ν).Y i) 0) +
    deriv (S ν) 0 (c.Y u i) (c.Y u i))]
  simp only [material_rule c A, Finset.sum_add_distrib, ← Finset.mul_sum, error, paired, material]
  ring

/-- The oblique projection of the transverse derivative of Z remains
in the source. No additional derivative of a corrected column occurs. -/
theorem raw (h : Raw c x e) (hv : c.ℓ c.V = 0)
    (hw : ∀ i j, c.ℓ ((x (y i)).w j) = 0)
    (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν)) (hs : Frame c b A S) :
    ColumnFlux.divergence (flux b S) =
      dy b * square c u A + error c u S + paired c u A (source c u e δ b) := by
  rw [identity hb hs]
  have he : material c b = source c u e δ b := by
    funext i
    simp only [material, source, fun ν => ((hb ν).derivY i).deriv,
      (hb (y i)).derivZ.deriv, fun ν => (hb ν).dV.deriv]
    exact h.transport hv i (hw i) u δ
  rw [he]

/-- Translate the displacement parameter so a second density can use
its own time or label coordinate as the base point. -/
theorem add_shifted {f g : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f s)
    (hg : DifferentiableAt ℝ g 0) :
    deriv (fun r => f r + g (r - s)) s = deriv f s + deriv g 0 := by
  have hd := hg.hasDerivAt.comp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
  rw [mul_one] at hd
  exact (hf.hasDerivAt.add hd).deriv

/-- Combine the time and label fluxes of Z with those of all the Yᵢ.
The transverse derivative of Z stays on the right in the signed Z balance. -/
theorem combine (h : Raw c x e) (hv : c.ℓ c.V = 0)
    (hw : ∀ i j, c.ℓ ((x (y i)).w j) = 0)
    (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν)) (hs : Frame c b A S)
    {zTime zFlux : ℝ → ℝ} {t₀ a₀ R : ℝ}
    (ht : DifferentiableAt ℝ zTime t₀) (ha : DifferentiableAt ℝ zFlux a₀)
    (hz : deriv zTime t₀ + deriv zFlux a₀ = R) :
    deriv (fun r => zTime r + flux b S t (r - t₀)) t₀ +
      deriv (fun r => zFlux r + flux b S a (r - a₀)) a₀ +
      (∑ i, deriv (flux b S (y i)) 0) =
      R + dy b * square c u A + error c u S + paired c u A (source c u e δ b) := by
  rw [add_shifted ht (flux_diff hb hs t), add_shifted ha (flux_diff hb hs a)]
  have hy := raw h hv hw hb hs
  unfold ColumnFlux.divergence at hy
  linarith only [hz, hy]

end
end Cusp.TransportFlux
