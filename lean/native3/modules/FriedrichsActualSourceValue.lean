import FriedrichsRepoJetIncrement
import FriedrichsCylinderSection
import FriedrichsLocalLift

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped NNReal ContDiff
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- This identifies the signed-kernel derivative in the actual vector
field with the derivative of its everywhere smooth representative. -/
theorem repoDerivativeCLM_ae_jet (a : Fin 3) (u : L2Cylinder p q E) :
    (⇑(repoDerivativeCLM hr i hp hq (ax a) u) : Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax [a] (coveredKernel (Cusp.Cartesian.kernel hr i) u) := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  have he : (⇑(repoDerivativeCLM hr i hp hq (ax a) u) : Cylinder3 p q → E) =ᵐ[volume]
      coveredKernel (fun z => fderiv ℝ k z (ax a)) u := by
    unfold repoDerivativeCLM
    apply compactKernel_ae
  filter_upwards [he] with x hx
  rw [hx]
  obtain ⟨z,rfl⟩ : ∃ z, cover3 z = x := ⟨cylinderSection x, cover3_cylinderSection x⟩
  rw [cylinderJet_cover3]
  exact (coveredKernel_derivative k u (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
    (((Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (n := (⊤ : ℕ∞))).of_le
    (by simp)) (locallyIntegrable_cover3 (Lp.memLp u)) z (ax a)).symm

variable (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
variable (A : Fin 3 → E → E →L[ℝ] E)
variable (K L : Fin 3 → ℝ≥0) (hA : ∀ j, LipschitzWith (L j) (A j))
variable (hK : ∀ j x, ‖A j x‖ ≤ K j)
variable (b : Fin 3 → L2Cylinder p q E)

/-- On the fixed-radius path the source is the genuine transport of
the sum of the original profile and the smoothed perturbation. -/
theorem repoApproximateTerm_ae_transport (hfₛ : ContDiff ℝ ∞ (f ∘ cover3))
    (a : Fin 3) (hb : (⇑(b a) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [a] f)
    (u : L2Cylinder p q E) :
    let V := fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) u x
    (⇑(repoApproximateTerm hr i hp hq f hf A K L hA hK b a u) : Cylinder3 p q → E) =ᵐ[volume]
      fun x => A a (V x) (cylinderJet ax [a] V x) := by
  dsimp only
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let D := repoDerivativeCLM hr i hp hq (ax a) u
  have hS : ContDiff ℝ ∞ (coveredKernel k u ∘ cover3) :=
    coveredKernel_contDiff (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
      (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (Lp.memLp u)
  have h : (⇑(repoApproximateTerm hr i hp hq f hf A K L hA hK b a u) : Cylinder3 p q → E) =ᵐ[volume]
      fun x => A a (f x + coveredKernel k u x) ((D + b a) x) :=
    coefficientLp_ae _ _ _ _
  filter_upwards [h, Lp.coeFn_add D (b a), hb, repoDerivativeCLM_ae_jet hr i hp hq a u]
    with x hx hadd hbx hdx
  rw [hx, hadd, Pi.add_apply, hdx, hbx, add_comm (cylinderJet ax [a] (coveredKernel k u) x)]
  obtain ⟨z,rfl⟩ : ∃ z, cover3 z = x := ⟨cylinderSection x, cover3_cylinderSection x⟩
  simp only [cylinderJet_cover3]
  change A a (f (cover3 z) + coveredKernel k u (cover3 z))
    (fderiv ℝ (f ∘ cover3) z (ax a) + fderiv ℝ (coveredKernel k u ∘ cover3) z (ax a)) =
    A a _ (fderiv ℝ ((f ∘ cover3) + (coveredKernel k u ∘ cover3)) z (ax a))
  have hd : fderiv ℝ ((f ∘ cover3) + (coveredKernel k u ∘ cover3)) z =
      fderiv ℝ (f ∘ cover3) z + fderiv ℝ (coveredKernel k u ∘ cover3) z :=
    ((hfₛ.differentiable (by simp) z).hasFDerivAt.add
      (hS.differentiable (by simp) z).hasFDerivAt).fderiv
  rw [hd, ContinuousLinearMap.add_apply]

def repoTransportSource (u : L2Cylinder p q E) (x : Cylinder3 p q) : E :=
  let V := fun y => f y + coveredKernel (Cusp.Cartesian.kernel hr i) u y
  ∑ a : Fin 3, A a (V x) (cylinderJet ax [a] V x)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem repoTransportSource_smooth
    (hfₛ : ContDiff ℝ ∞ (f ∘ cover3)) (hAₛ : ∀ j, ContDiff ℝ ∞ (A j))
    (u : L2Cylinder p q E) :
    ContDiff ℝ ∞ (repoTransportSource hr i f A u ∘ cover3) := by
  let V := fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) u x
  have hS : ContDiff ℝ ∞ (coveredKernel (Cusp.Cartesian.kernel hr i) u ∘ cover3) :=
    coveredKernel_contDiff (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
      (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (Lp.memLp u)
  have hV : ContDiff ℝ ∞ (V ∘ cover3) := hfₛ.add hS
  change ContDiff ℝ ∞ (fun z => ∑ a : Fin 3, A a (V (cover3 z)) (cylinderJet ax [a] V (cover3 z)))
  simp_rw [cylinderJet_cover3]
  exact ContDiff.sum fun a _ =>
    ((hAₛ a).comp hV).clm_apply (Cusp.Composition.smooth ax [a] hV)

theorem repoTransportSource_ae
    (hfₛ : ContDiff ℝ ∞ (f ∘ cover3))
    (hb : ∀ a, (⇑(b a) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [a] f)
    (u : L2Cylinder p q E) :
    (⇑(∑ a, repoApproximateTerm hr i hp hq f hf A K L hA hK b a u) : Cylinder3 p q → E) =ᵐ[volume]
      repoTransportSource hr i f A u := by
  let V := fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) u x
  let G := fun a => repoApproximateTerm hr i hp hq f hf A K L hA hK b a u
  have h (a : Fin 3) : (⇑(G a) : Cylinder3 p q → E) =ᵐ[volume]
      fun x => A a (V x) (cylinderJet ax [a] V x) :=
    repoApproximateTerm_ae_transport hr i hp hq f hf A K L hA hK b hfₛ a (hb a) u
  have ht (s : Finset (Fin 3)) :
      (⇑(∑ a ∈ s, G a) : Cylinder3 p q → E) =ᵐ[volume]
        fun x => ∑ a ∈ s, A a (V x) (cylinderJet ax [a] V x) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero E 2 (volume : Measure (Cylinder3 p q)))
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (G a) (∑ x ∈ s, G x), h a, ih] with x hx ha' hs
      exact hx.trans (by rw [Pi.add_apply, ha', hs])
  exact ht Finset.univ

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoDerivativeCLM_ae_jet
#print axioms Cusp.LocalConstruction.repoApproximateTerm_ae_transport

#print axioms Cusp.LocalConstruction.repoTransportSource_smooth
#print axioms Cusp.LocalConstruction.repoTransportSource_ae
