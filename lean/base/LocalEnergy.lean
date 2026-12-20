import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Local energy identities along coordinate lines

The state space V is a real normed vector space. A matrix in an energy flux
is represented by the continuous bilinear form (u,v) ↦ uᵀ A v. In particular
the symmetrizer can vary along each line. The conclusions use ordinary
derivatives of the fluxes. No assertion about integrability or boundary
terms is needed for these pointwise identities.
-/

namespace Cusp.LocalEnergy

noncomputable section

/-- The two arguments correspond to the left and right state columns. -/
abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiate both copies of H as well as the coefficient A.
Symmetry is needed only at the evaluation point. -/
theorem quadratic_rule {A : ℝ → Form V} {H : ℝ → V} {r : ℝ} {A' : Form V} {H' : V}
    (hA : HasDerivAt A A' r) (hH : HasDerivAt H H' r)
    (hs : ∀ u v, A r u v = A r v u) :
    HasDerivAt (fun s => A s (H s) (H s))
      (2 * A r (H r) H' + A' (H r) (H r)) r := by
  apply ((hA.clm_apply hH).clm_apply hH).congr_deriv
  rw [ContinuousLinearMap.add_apply, hs H' (H r)]
  ring

variable {ι X : Type*}

/-- The slice parameter is displacement from the point x. For coordinate
lines in a chart one takes line i s = x + s eᵢ. -/
def sliceDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (line : ι → ℝ → X) (i : ι) (f : X → W) : W :=
  deriv (fun s => f (line i s)) 0

set_option maxHeartbeats 600000 in
/-- The two occurrences of H on a single coordinate line have the same
derivative. Replacing the point on this line by x uses only the centering
identity at zero. -/
theorem slice_rule (x : X) (line : ι → ℝ → X) (i : ι) (H : X → V) (A : X → Form V)
    (hx : line i 0 = x)
    (hH : DifferentiableAt ℝ (fun s => H (line i s)) 0)
    (hA : DifferentiableAt ℝ (fun s => A (line i s)) 0)
    (hs : ∀ u v, A x u v = A x v u) :
    sliceDeriv line i (fun z => A z (H z) (H z)) =
      2 * A x (H x) (sliceDeriv line i H) + sliceDeriv line i A (H x) (H x) := by
  subst x
  let a : ℝ → Form V := fun r => A (line i r)
  let u : ℝ → V := fun r => H (line i r)
  have ha : HasDerivAt a (deriv a 0) 0 := DifferentiableAt.hasDerivAt (f := a) hA
  have hu : HasDerivAt u (deriv u 0) 0 := DifferentiableAt.hasDerivAt (f := u) hH
  exact (quadratic_rule (V := V) (A := a) (H := u) (r := 0)
    (A' := deriv a 0) (H' := deriv u 0) ha hu hs).deriv

/-- The coefficient term is the bilinear form obtained by summing the
directional derivatives of the flux matrices, evaluated on the fixed H(x).
No derivatives of H enter this term. -/
theorem divergence (S : Finset ι) (x : X) (line : ι → ℝ → X)
    (H : X → V) (A : ι → X → Form V)
    (hx : ∀ i ∈ S, line i 0 = x)
    (hH : ∀ i ∈ S, DifferentiableAt ℝ (fun s => H (line i s)) 0)
    (hA : ∀ i ∈ S, DifferentiableAt ℝ (fun s => A i (line i s)) 0)
    (hs : ∀ i ∈ S, ∀ u v, A i x u v = A i x v u) :
    (∑ i ∈ S, sliceDeriv line i (fun z => A i z (H z) (H z))) =
      2 * (∑ i ∈ S, A i x (H x) (sliceDeriv line i H)) +
      (∑ i ∈ S, sliceDeriv line i (A i) (H x) (H x)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    slice_rule x line i H (A i) (hx i hi) (hH i hi) (hA i hi) (hs i hi)

/-- The inhomogeneous symmetric system in Section 9. The index set S includes
time, the label direction and all transverse directions. At x the principal
operators P are respectively J I, J σ I + M and J Dᵢ. The flux coefficients
A are their products with the symmetrizer B at x. Their derivatives use the
whole varying coefficient, including derivatives of the symmetrizer. -/
theorem basic (S : Finset ι) (x : X) (line : ι → ℝ → X)
    (H : X → V) (A : ι → X → Form V) (B : Form V) (P : ι → V →L[ℝ] V) (f : V)
    (hx : ∀ i ∈ S, line i 0 = x)
    (hH : ∀ i ∈ S, DifferentiableAt ℝ (fun s => H (line i s)) 0)
    (hA : ∀ i ∈ S, DifferentiableAt ℝ (fun s => A i (line i s)) 0)
    (hs : ∀ i ∈ S, ∀ u v, A i x u v = A i x v u)
    (factor : ∀ i ∈ S, ∀ u v, A i x u v = B u (P i v))
    (equation : (∑ i ∈ S, P i (sliceDeriv line i H)) = f) :
    (∑ i ∈ S, sliceDeriv line i (fun z => A i z (H z) (H z))) =
      2 * B (H x) f + (∑ i ∈ S, sliceDeriv line i (A i) (H x) (H x)) := by
  have tested : (∑ i ∈ S, A i x (H x) (sliceDeriv line i H)) = B (H x) f := by
    rw [← equation, map_sum]
    exact Finset.sum_congr rfl fun i hi => factor i hi _ _
  rw [divergence S x line H A hx hH hA hs, tested]

/-- In Section 10 only the directions S (time and the label) have symmetric
flux matrices for the modified test B. The other directions T are retained
as first derivatives on the right. No symmetry in those directions is used. -/
theorem partial_flux [DecidableEq ι] (S T : Finset ι) (x : X) (line : ι → ℝ → X)
    (H : X → V) (A : ι → X → Form V) (B : Form V) (P : ι → V →L[ℝ] V) (f : V)
    (hx : ∀ i ∈ S ∪ T, line i 0 = x)
    (hH : ∀ i ∈ S ∪ T, DifferentiableAt ℝ (fun s => H (line i s)) 0)
    (hA : ∀ i ∈ S, DifferentiableAt ℝ (fun s => A i (line i s)) 0)
    (hs : ∀ i ∈ S, ∀ u v, A i x u v = A i x v u)
    (factor : ∀ i ∈ S, ∀ u v, A i x u v = B u (P i v))
    (equation : (∑ i ∈ S, P i (sliceDeriv line i H)) +
      (∑ i ∈ T, P i (sliceDeriv line i H)) = f) :
    (∑ i ∈ S, sliceDeriv line i (fun z => A i z (H z) (H z))) =
      2 * B (H x) f - 2 * (∑ i ∈ T, B (H x) (P i (sliceDeriv line i H))) +
      (∑ i ∈ S, sliceDeriv line i (A i) (H x) (H x)) := by
  have eqS := eq_sub_of_add_eq equation
  rw [basic S x line H A B P _ (fun i hi => hx i (Finset.mem_union_left T hi))
    (fun i hi => hH i (Finset.mem_union_left T hi)) hA hs factor eqS]
  rw [map_sub, map_sum, mul_sub]

/-- On a rectangular period cell, the sum of the derivatives along spatial
coordinate lines is the trace of the Fréchet derivative used for the divergence
theorem. Here P is the vector of spatial energy fluxes. -/
theorem spatial_trace [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} {P : (ι → ℝ) → ι → ℝ} {D : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hP : HasFDerivAt P D x) :
    (∑ i : ι, deriv (fun r : ℝ => P (x + r • (Pi.single i 1 : ι → ℝ)) i) 0) =
      ∑ i : ι, D (Pi.single i 1 : ι → ℝ) i := by
  apply Finset.sum_congr rfl
  intro i _
  let v : ι → ℝ := Pi.single i 1
  have hv : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hpv := hP.comp_hasDerivAt_of_eq 0 hv (by simp)
  let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (pr.hasFDerivAt.comp_hasDerivAt 0 hpv).deriv

end

end Cusp.LocalEnergy
