import Corrected
import LocalEnergy

/-!
# The state fluxes in Section 9

The coordinate curves are the same ones used to differentiate Z and Bᵢ*.
Their three principal matrices are fixed by the definition of Jℒ. We first
differentiate one quadratic flux, then sum the time, label and transverse
derivatives. The final identity includes all highest-order state columns
and leaves their sources in the form Jℒ(H).
-/

namespace Cusp.ColumnFlux
open Cusp.Column Cusp.Column.Dir Cusp.Corrected Cusp.LocalEnergy

noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The three principal coefficients of the operator Jℒ. -/
def principal (c : Coeff ι E) : Dir ι → E →L[ℝ] E
  | t => c.J • ContinuousLinearMap.id ℝ E
  | a => (c.J * c.σ) • ContinuousLinearMap.id ℝ E + c.M
  | y i => c.J • c.D i

/-- The symmetrizer composed with the principal coefficient in the
second argument. -/
def matrix (c : Coeff ι E) (A : Form E) (ν : Dir ι) : Form E :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip (principal c ν)).comp A

theorem matrix_apply (c : Coeff ι E) (A : Form E) (ν : Dir ι) (v w : E) :
    matrix c A ν v w = A v (principal c ν w) := rfl

theorem matrix_time (c : Coeff ι E) (A : Form E) (v w : E) :
    matrix c A t v w = c.J * A v w := by
  change A v (c.J • w) = _
  rw [map_smul, smul_eq_mul]

theorem matrix_normal (c : Coeff ι E) (A : Form E) (v w : E) :
    matrix c A a v w = c.J * c.σ * A v w + A v (c.M w) := by
  change A v ((c.J * c.σ) • w + c.M w) = _
  rw [map_add, map_smul, smul_eq_mul]

theorem matrix_transverse (c : Coeff ι E) (A : Form E) (i : ι) (v w : E) :
    matrix c A (y i) v w = c.J * A v (c.D i w) := by
  change A v (c.J • c.D i w) = _
  rw [map_smul, smul_eq_mul]

/-- The coefficient on direction ν varies along the ν-th coordinate line.
Both the principal coefficient and the symmetrizer are allowed to vary. -/
def matrixCurve (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E)
    (ν : Dir ι) (s : ℝ) := matrix ((b ν).coeff s) (S ν s) ν

structure Frame (c : Coeff ι E) (b : Dir ι → Curve ι E)
    (A : Form E) (S : Dir ι → ℝ → Form E) : Prop where
  center : ∀ ν, S ν 0 = A
  symm : ∀ v w, A v w = A w v
  normal : ∀ v w, A v (c.M w) = A w (c.M v)
  transverse : ∀ i v w, A v (c.D i w) = A w (c.D i v)
  diff : ∀ ν, DifferentiableAt ℝ (matrixCurve b S ν) 0

variable {c : Coeff ι E} {b : Dir ι → Curve ι E} {A : Form E}
    {S : Dir ι → ℝ → Form E}

theorem Frame.symmetric (hf : Frame c b A S) (ν : Dir ι) (v w : E) :
    matrix c A ν v w = matrix c A ν w v := by
  cases ν with
  | t => rw [matrix_time, matrix_time, hf.symm v w]
  | a => rw [matrix_normal, matrix_normal, hf.symm v w, hf.normal v w]
  | y i => rw [matrix_transverse, matrix_transverse, hf.transverse i v w]

def quadratic (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E)
    (H : Dir ι → ℝ → E) (ν : Dir ι) (s : ℝ) :=
  matrixCurve b S ν s (H ν s) (H ν s)

set_option maxHeartbeats 300000 in
/-- Product rule in a single direction. In the last term the column is
fixed at its central value v. -/
theorem line_rule (hf : Frame c b A S) (hc : ∀ ν, (b ν).coeff 0 = c)
    (H : Dir ι → ℝ → E) (v : E) (hv : ∀ ν, H ν 0 = v)
    (hd : ∀ ν, DifferentiableAt ℝ (H ν) 0) (ν : Dir ι) :
    HasDerivAt (quadratic b S H ν)
      (2 * A v (principal c ν (deriv (H ν) 0)) + deriv (matrixCurve b S ν) 0 v v) 0 := by
  have h₀ : matrixCurve b S ν 0 = matrix c A ν := by
    rw [matrixCurve, hc, hf.center]
  have hs : ∀ v w, matrixCurve b S ν 0 v w = matrixCurve b S ν 0 w v := by
    rw [h₀]
    exact hf.symmetric ν
  have ha : HasDerivAt (matrixCurve b S ν) (deriv (matrixCurve b S ν) 0) 0 :=
    DifferentiableAt.hasDerivAt (f := matrixCurve b S ν) (hf.diff ν)
  have hh := LocalEnergy.quadratic_rule (V := E) (A := matrixCurve b S ν)
    (H := H ν) (r := 0) (A' := deriv (matrixCurve b S ν) 0) (H' := deriv (H ν) 0)
    ha (hd ν).hasDerivAt hs
  rw [h₀, hv, matrix_apply] at hh
  exact hh

variable [Fintype ι]

theorem principal_sum (c : Coeff ι E) (f : Dir ι → E) :
    principal c t (f t) + principal c a (f a) +
      (∑ i, principal c (y i) (f (y i))) = c.JL f := by
  change c.J • f t + ((c.J * c.σ) • f a + c.M (f a)) +
    (∑ i, c.J • c.D i (f (y i))) = c.JL f
  simp only [Coeff.JL, Coeff.along, smul_add, smul_smul, Finset.smul_sum]
  abel

/-- Time derivative of the density plus the spatial divergence of the fluxes. -/
def divergence (F : Dir ι → ℝ → ℝ) :=
  deriv (F t) 0 + deriv (F a) 0 + ∑ i, deriv (F (y i)) 0

/-- The coefficient term Hᵀ𝒟H. The derivatives fall on the entire matrix
in each direction. -/
def defect (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E) (v : E) :=
  deriv (matrixCurve b S t) 0 v v + deriv (matrixCurve b S a) 0 v v +
    ∑ i, deriv (matrixCurve b S (y i)) 0 v v

theorem basic (hf : Frame c b A S) (hc : ∀ ν, (b ν).coeff 0 = c)
    (H : Dir ι → ℝ → E) (v : E) (hv : ∀ ν, H ν 0 = v)
    (hd : ∀ ν, DifferentiableAt ℝ (H ν) 0) :
    divergence (quadratic b S H) =
      2 * A v (c.JL (fun ν => deriv (H ν) 0)) + defect b S v := by
  rw [← principal_sum]
  simp only [divergence, fun ν => (line_rule hf hc H v hv hd ν).deriv, defect,
    Finset.sum_add_distrib, map_add, map_sum, mul_add, Finset.mul_sum]
  abel


/-- No transverse correction is needed for the state Z. -/
theorem state (u : Data ι E) (x : Dir ι → Data ι E)
    (δ : Dir ι → Change ι E) (b : Dir ι → Curve ι E)
    (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν))
    (A : Form E) (S : Dir ι → ℝ → Form E) (hf : Frame c b A S) :
    divergence (quadratic b S (fun ν => (b ν).Z)) =
      2 * A (c.Z u) (c.JL (fun ν => deriv (b ν).Z 0)) + defect b S (c.Z u) := by
  refine basic hf (fun ν => (hb ν).coeff) (fun ν => (b ν).Z) (c.Z u) ?_
    (fun ν => (hb ν).derivZ.differentiableAt)
  intro ν
  change ((b ν).coeff 0).Z ((b ν).data 0) = c.Z u
  rw [(hb ν).coeff, (hb ν).data]

/-- The derivative of Bᵢ* includes the derivatives of V, R and J. -/
theorem transverse (hJ : 0 < c.J) (u : Data ι E) (x : Dir ι → Data ι E)
    (δ : Dir ι → Change ι E) (b : Dir ι → Curve ι E)
    (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν))
    (dR : Dir ι → E) (dJ : Dir ι → ℝ)
    (hR' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).R) (dR ν) 0)
    (hJ' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).J) (dJ ν) 0)
    (A : Form E) (S : Dir ι → ℝ → Form E) (hf : Frame c b A S) (i : ι) :
    divergence (quadratic b S (fun ν => Bcurve (b ν) i)) =
      2 * A (B c u i) (c.JL (fun ν => deriv (Bcurve (b ν) i) 0)) +
        defect b S (B c u i) := by
  refine basic hf (fun ν => (hb ν).coeff) (fun ν => Bcurve (b ν) i) (B c u i) ?_
    (fun ν => (hasDerivAt_B hJ (hb ν) (hR' ν) (hJ' ν) i).differentiableAt)
  intro ν
  change B ((b ν).coeff 0) ((b ν).data 0) i = B c u i
  rw [(hb ν).coeff, (hb ν).data]

/-- Differentiate the sum of the state flux and the finite family
of transverse fluxes. The last step exchanges the two transverse sums. -/
theorem divergence_sum (F : Dir ι → ℝ → ℝ) (G : ι → Dir ι → ℝ → ℝ)
    (hF : ∀ ν, DifferentiableAt ℝ (F ν) 0)
    (hG : ∀ i ν, DifferentiableAt ℝ (G i ν) 0) :
    divergence (fun ν s => F ν s + ∑ i, G i ν s) =
      divergence F + ∑ i, divergence (G i) := by
  have hd (ν : Dir ι) : deriv (fun s => F ν s + ∑ i, G i ν s) 0 =
      deriv (F ν) 0 + ∑ i, deriv (G i ν) 0 := by
    exact ((hF ν).hasDerivAt.add (HasDerivAt.sum (u := Finset.univ)
      (A := fun i => G i ν) (A' := fun i => deriv (G i ν) 0)
      (fun i _ => (hG i ν).hasDerivAt))).deriv
  simp only [divergence, hd, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => deriv (G i (y j)) 0)]
  abel

def totalFlux (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E)
    (ν : Dir ι) (s : ℝ) :=
  quadratic b S (fun κ => (b κ).Z) ν s +
    ∑ i, quadratic b S (fun κ => Bcurve (b κ) i) ν s

def totalDivergence (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E) :=
  divergence (totalFlux b S)

/-- The time component is precisely the density J S² of Section 9. -/
theorem density (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E) (s : ℝ) :
    totalFlux b S t s = ((b t).coeff s).J *
      (S t s ((b t).Z s) ((b t).Z s) +
        ∑ i, S t s (Bcurve (b t) i s) (Bcurve (b t) i s)) := by
  simp only [totalFlux, quadratic, matrixCurve, matrix_time, mul_add, Finset.mul_sum]

set_option maxHeartbeats 300000 in
/-- The total highest-order flux uses derivatives of the actual sum.
The MR cancellation and the source decomposition can be applied separately. -/
theorem total (hJ : 0 < c.J) (u : Data ι E) (x : Dir ι → Data ι E)
    (δ : Dir ι → Change ι E) (b : Dir ι → Curve ι E)
    (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν))
    (dR : Dir ι → E) (dJ : Dir ι → ℝ)
    (hR' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).R) (dR ν) 0)
    (hJ' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).J) (dJ ν) 0)
    (A : Form E) (S : Dir ι → ℝ → Form E) (hf : Frame c b A S) :
    totalDivergence b S =
      2 * A (c.Z u) (c.JL (fun ν => deriv (b ν).Z 0)) +
      (∑ i, 2 * A (B c u i) (c.JL (fun ν => deriv (Bcurve (b ν) i) 0))) +
      defect b S (c.Z u) + ∑ i, defect b S (B c u i) := by
  have hF (ν : Dir ι) : DifferentiableAt ℝ (quadratic b S (fun κ => (b κ).Z) ν) 0 := by
    exact (line_rule hf (fun κ => (hb κ).coeff) (fun κ => (b κ).Z) (c.Z u)
      (fun κ => by
        change ((b κ).coeff 0).Z ((b κ).data 0) = c.Z u
        rw [(hb κ).coeff, (hb κ).data])
      (fun κ => (hb κ).derivZ.differentiableAt) ν).differentiableAt
  have hG (i : ι) (ν : Dir ι) :
      DifferentiableAt ℝ (quadratic b S (fun κ => Bcurve (b κ) i) ν) 0 := by
    exact (line_rule hf (fun κ => (hb κ).coeff) (fun κ => Bcurve (b κ) i) (B c u i)
      (fun κ => by
        change B ((b κ).coeff 0) ((b κ).data 0) i = B c u i
        rw [(hb κ).coeff, (hb κ).data])
      (fun κ => (hasDerivAt_B hJ (hb κ) (hR' κ) (hJ' κ) i).differentiableAt) ν).differentiableAt
  unfold totalDivergence totalFlux
  rw [divergence_sum (quadratic b S (fun ν => (b ν).Z))
    (fun i => quadratic b S (fun ν => Bcurve (b ν) i)) hF hG,
    state u x δ b hb A S hf]
  simp only [transverse hJ u x δ b hb dR dJ hR' hJ' A S hf, Finset.sum_add_distrib]
  abel

end
end Cusp.ColumnFlux

