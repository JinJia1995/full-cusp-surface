import LowTest
import Column

/-!
# Testing the low order Z equation

We differentiate the two quadratic fluxes in time and in the label.
Self-adjointness of M suffices for both products. The transverse
derivatives stay in the source, so no commutation with Dᵢ is needed.
-/

namespace Cusp.LowTest.Jet
open Coercive LocalEnergy
noncomputable section

variable {K V : Type*} [TopologicalSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : Family K V} (j : Jet f)

/-- The multiplier acts on the left vector of the varying form A. -/
theorem test_left (ν s b : ℝ) (u v : V) :
    j.test ν s b u v = f.A (j.κ s b) (u - (ν * j.ω b) • f.M (j.κ s b) u) v := by
  simp only [test, B, ContinuousLinearMap.comp_apply, map_sub, map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]

theorem test_symm (ν s b : ℝ) (u v : V) :
    j.test ν s b u v = j.test ν s b v u := by
  simp only [test, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply]
  rw [f.symm _ u v, f.adjoint _ u v, f.symm _ u (f.M _ v)]

/-- The source without a spacing factor may be paired with MZ. -/
theorem test_adjoint (ν s b : ℝ) (u v : V) :
    j.test ν s b (f.M (j.κ s b) u) v = j.test ν s b u (f.M (j.κ s b) v) := by
  simp only [test, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply]
  rw [f.adjoint _ u v, f.adjoint _ (f.M _ u) v]

def zTimeForm (ν s : ℝ) : Form V := j.J s j.a • j.test ν s j.a

def zFluxForm (ν b : ℝ) : Form V :=
  (j.J j.t b * j.σ j.t b) • j.test ν j.t b +
    (B f (j.κ j.t b) - (ν * j.ω b) • Q f (j.κ j.t b))

theorem zTimeForm_apply (ν s : ℝ) (u v : V) :
    j.zTimeForm ν s u v = j.J s j.a * j.test ν s j.a u v := rfl

theorem zFluxForm_apply (ν b : ℝ) (u v : V) :
    j.zFluxForm ν b u v = j.J j.t b * j.σ j.t b * j.test ν j.t b u v +
      j.test ν j.t b u (f.M (j.κ j.t b) v) := by
  rw [← j.test_adjoint]
  rfl

/-- Work in an arbitrary space of coefficients before specializing to
bilinear forms. The two rules differentiate only factors in their line. -/
theorem time_product {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {t u : ℝ} {J : ℝ → ℝ} {A B : ℝ → W} {A' B' : W}
    (h : ℝ) (dJ : HasDerivAt J u t) (dA : HasDerivAt A A' t) (dB : HasDerivAt B B' t) :
    HasDerivAt (fun s => J s • (A s - h • B s))
      (deriv (fun s => J s • (A s - h • B s)) t) t := by
  have hd := dJ.smul (dA.sub (dB.const_smul h))
  exact hd.congr_deriv hd.deriv.symm

theorem normal_product {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a u v w : ℝ} {J σ ω : ℝ → ℝ} {A B Q : ℝ → W} {A' B' Q' : W}
    (ν : ℝ) (dJ : HasDerivAt J u a) (dσ : HasDerivAt σ v a) (dω : HasDerivAt ω w a)
    (dA : HasDerivAt A A' a) (dB : HasDerivAt B B' a) (dQ : HasDerivAt Q Q' a) :
    HasDerivAt (fun b => (J b * σ b) • (A b - (ν * ω b) • B b) + (B b - (ν * ω b) • Q b))
      (deriv (fun b => (J b * σ b) • (A b - (ν * ω b) • B b) +
        (B b - (ν * ω b) • Q b)) a) a := by
  have dh := dω.const_mul ν
  have hd := ((dJ.mul dσ).smul (dA.sub (dh.smul dB))).add (dB.sub (dh.smul dQ))
  exact hd.congr_deriv hd.deriv.symm

theorem zTimeForm_hasDeriv (ν : ℝ) :
    HasDerivAt (j.zTimeForm ν) (deriv (j.zTimeForm ν) j.t) j.t :=
  time_product (W := Form V) (ν * j.ω j.a) j.dJt j.dAt j.dBt

theorem zFluxForm_hasDeriv (ν : ℝ) :
    HasDerivAt (j.zFluxForm ν) (deriv (j.zFluxForm ν) j.a) j.a :=
  normal_product (W := Form V) ν j.dJa j.dσa j.dω j.dAa j.dBa j.dQa

def zTime (ν : ℝ) (z : ℝ → ℝ → V) (s : ℝ) : ℝ :=
  j.J s j.a * j.test ν s j.a (z s j.a) (z s j.a)

def zFlux (ν : ℝ) (z : ℝ → ℝ → V) (b : ℝ) : ℝ :=
  j.J j.t b * j.σ j.t b * j.test ν j.t b (z j.t b) (z j.t b) +
    j.test ν j.t b (z j.t b) (f.M (j.κ j.t b) (z j.t b))

variable (ν : ℝ) (z : ℝ → ℝ → V)

set_option maxHeartbeats 800000 in
theorem zTime_hasDeriv (ht : DifferentiableAt ℝ (fun s => z s j.a) j.t) :
    HasDerivAt (j.zTime ν z)
      (2 * j.zTimeForm ν j.t (z j.t j.a) (deriv (fun s => z s j.a) j.t) +
        deriv (j.zTimeForm ν) j.t (z j.t j.a) (z j.t j.a)) j.t := by
  refine quadratic_rule (V := V) (A := j.zTimeForm ν) (H := fun s => z s j.a) (r := j.t)
    (A' := deriv (j.zTimeForm ν) j.t) (H' := deriv (fun s => z s j.a) j.t)
    (j.zTimeForm_hasDeriv ν) ht.hasDerivAt ?_
  intro u v
  rw [zTimeForm_apply, zTimeForm_apply, j.test_symm _ _ _ u v]

set_option maxHeartbeats 800000 in
theorem zFlux_hasDeriv (ha : DifferentiableAt ℝ (z j.t) j.a) :
    HasDerivAt (j.zFlux ν z)
      (2 * j.zFluxForm ν j.a (z j.t j.a) (deriv (z j.t) j.a) +
        deriv (j.zFluxForm ν) j.a (z j.t j.a) (z j.t j.a)) j.a := by
  have he : j.zFlux ν z = fun b => j.zFluxForm ν b (z j.t b) (z j.t b) := by
    funext b
    rw [zFluxForm_apply]
    rfl
  rw [he]
  refine quadratic_rule (V := V) (A := j.zFluxForm ν) (H := z j.t) (r := j.a)
    (A' := deriv (j.zFluxForm ν) j.a) (H' := deriv (z j.t) j.a)
    (j.zFluxForm_hasDeriv ν) ha.hasDerivAt ?_
  intro u v
  rw [zFluxForm_apply, zFluxForm_apply, j.test_symm _ _ _ u v,
    ← j.test_adjoint _ _ _ u v, j.test_symm _ _ _ (f.M _ u) v]

theorem zTime_diff (ht : DifferentiableAt ℝ (fun s => z s j.a) j.t) :
    DifferentiableAt ℝ (j.zTime ν z) j.t := (j.zTime_hasDeriv ν z ht).differentiableAt

theorem zFlux_diff (ha : DifferentiableAt ℝ (z j.t) j.a) :
    DifferentiableAt ℝ (j.zFlux ν z) j.a := (j.zFlux_hasDeriv ν z ha).differentiableAt

/-- The coefficient derivatives give exactly the production form of
LowTest. The remaining term contains only derivatives of the state. -/
theorem zRule (ht : DifferentiableAt ℝ (fun s => z s j.a) j.t)
    (ha : DifferentiableAt ℝ (z j.t) j.a) :
    deriv (j.zTime ν z) j.t + deriv (j.zFlux ν z) j.a =
      j.production ν (z j.t j.a) (z j.t j.a) +
      2 * j.test ν j.t j.a (z j.t j.a)
        (f.M j.k (deriv (z j.t) j.a) + j.J j.t j.a •
          (deriv (fun s => z s j.a) j.t + j.σ j.t j.a • deriv (z j.t) j.a)) := by
  have hp : j.production ν = deriv (j.zTimeForm ν) j.t + deriv (j.zFluxForm ν) j.a := rfl
  rw [(j.zTime_hasDeriv ν z ht).deriv, (j.zFlux_hasDeriv ν z ha).deriv, hp,
    zTimeForm_apply, zFluxForm_apply]
  simp only [k, ContinuousLinearMap.add_apply, map_add, map_smul, smul_eq_mul]
  ring

variable {ι : Type*} [Fintype ι]

/-- Equation (Z) with the transverse derivative on the right. Both
source terms retain their original factors, including M on Q. -/
theorem zBalance (ht : DifferentiableAt ℝ (fun s => z s j.a) j.t)
    (ha : DifferentiableAt ℝ (z j.t) j.a)
    (D : ι → V →L[ℝ] V) (zy : ι → V) (Q₀ Q : V)
    (eq : f.M j.k (deriv (z j.t) j.a) + j.J j.t j.a •
      (deriv (fun s => z s j.a) j.t + j.σ j.t j.a • deriv (z j.t) j.a +
        ∑ i, D i (zy i)) = f.M j.k Q + j.J j.t j.a • Q₀) :
    deriv (j.zTime ν z) j.t + deriv (j.zFlux ν z) j.a =
      j.production ν (z j.t j.a) (z j.t j.a) -
        2 * j.J j.t j.a * (∑ i, j.test ν j.t j.a (z j.t j.a) (D i (zy i))) +
        2 * j.J j.t j.a * j.test ν j.t j.a (z j.t j.a) Q₀ +
        2 * j.test ν j.t j.a (z j.t j.a) (f.M j.k Q) := by
  rw [smul_add, ← add_assoc] at eq
  rw [j.zRule ν z ht ha, eq_sub_of_add_eq eq, map_sub, map_add, map_smul, map_smul,
    map_sum, smul_eq_mul, smul_eq_mul]
  ring

open Column
variable {c : Coeff ι V} {x : Dir ι → Data ι V} {e : Errors ι V}

/-- Recover the source from the raw equations and the derivatives of
the coefficients, keeping the test at the same graph point. -/
theorem zRaw (h : Raw c x e) (hR : c.M c.R = 0) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (u : Data ι V) (δ : Dir ι → Change ι V)
    (hJ : j.J j.t j.a = c.J) (hσ : j.σ j.t j.a = c.σ) (hM : f.M j.k = c.M)
    (hz : z j.t j.a = c.Z u)
    (ht : HasDerivAt (fun s => z s j.a) (c.dZ u (x .t) (δ .t)) j.t)
    (ha : HasDerivAt (z j.t) (c.dZ u (x .a) (δ .a)) j.a) :
    deriv (j.zTime ν z) j.t + deriv (j.zFlux ν z) j.a =
      j.production ν (c.Z u) (c.Z u) -
        2 * c.J * (∑ i, j.test ν j.t j.a (c.Z u) (c.D i (c.dZ u (x (.y i)) (δ (.y i))))) +
        2 * c.J * j.test ν j.t j.a (c.Z u) (c.Q₀ e u δ) +
        2 * j.test ν j.t j.a (c.Z u) (c.M (c.Q e u δ)) := by
  have eq := j.zBalance ν z ht.differentiableAt ha.differentiableAt c.D
    (fun i => c.dZ u (x (.y i)) (δ (.y i))) (c.Q₀ e u δ) (c.Q e u δ) (by
      rw [ht.deriv, ha.deriv, hJ, hσ, hM]
      exact h.state hR hRi u δ)
  rwa [hz, hJ, hM] at eq

/-- Center the two coordinate curves at the jet. Only values on these
lines are used. Their common value is counted once. -/
def zLines (c : Coeff ι V) (u : Data ι V) (b : Dir ι → Curve ι V) (s a : ℝ) : V :=
  (b .t).Z (s - j.t) + (b .a).Z (a - j.a) - c.Z u

/-- The fluxes now use the same curves that realize the differentiated
state and transverse columns. There is no division by J. -/
theorem zCurves (h : Raw c x e) (hR : c.M c.R = 0) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (u : Data ι V) (δ : Dir ι → Change ι V) (b : Dir ι → Curve ι V)
    (hb : ∀ d, (b d).Realizes c u (x d) (δ d))
    (hJ : j.J j.t j.a = c.J) (hσ : j.σ j.t j.a = c.σ) (hM : f.M j.k = c.M) :
    DifferentiableAt ℝ (j.zTime ν (j.zLines c u b)) j.t ∧
    DifferentiableAt ℝ (j.zFlux ν (j.zLines c u b)) j.a ∧
    deriv (j.zTime ν (j.zLines c u b)) j.t + deriv (j.zFlux ν (j.zLines c u b)) j.a =
      j.production ν (c.Z u) (c.Z u) -
        2 * c.J * (∑ i, j.test ν j.t j.a (c.Z u) (c.D i (deriv (b (.y i)).Z 0))) +
        2 * c.J * j.test ν j.t j.a (c.Z u) (c.Q₀ e u δ) +
        2 * j.test ν j.t j.a (c.Z u) (c.M (c.Q e u δ)) := by
  have h0 (d : Dir ι) : (b d).Z 0 = c.Z u := by
    rw [Curve.Z, (hb d).coeff, (hb d).data]
  have shift (d : Dir ι) (r : ℝ) :
      HasDerivAt (fun s => (b d).Z (s-r)) (c.dZ u (x d) (δ d)) r := by
    have hd := (hb d).derivZ.scomp_of_eq r ((hasDerivAt_id' r).sub_const r) (by simp)
    simpa only [one_smul, Function.comp_def] using hd
  have ht : HasDerivAt (fun s => j.zLines c u b s j.a) (c.dZ u (x .t) (δ .t)) j.t := by
    simp only [zLines, sub_self, h0, add_sub_cancel_right]
    exact shift .t j.t
  have ha : HasDerivAt (j.zLines c u b j.t) (c.dZ u (x .a) (δ .a)) j.a := by
    change HasDerivAt (fun a => j.zLines c u b j.t a) _ _
    simp only [zLines, sub_self, h0, add_sub_cancel_left]
    exact shift .a j.a
  refine ⟨j.zTime_diff ν _ ht.differentiableAt, j.zFlux_diff ν _ ha.differentiableAt, ?_⟩
  simp only [fun d => (hb d).derivZ.deriv]
  exact j.zRaw ν _ h hR hRi u δ hJ hσ hM (by simp [zLines, h0]) ht ha

end
end Cusp.LowTest.Jet
