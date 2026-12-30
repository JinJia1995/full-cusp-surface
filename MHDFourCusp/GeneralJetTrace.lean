import MHDFourCusp.GeneralJetProduct
import MHDFourCusp.GeneralJetCoefficients

/-!
# Label traces for the physical compression coefficients

The linearization of the physical genuine nonlinearity along the
outgoing column gives the second term of Q. Both identities below
are identities of all three components of the actual label jets.
-/

set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set
open scoped ContDiff

namespace Triple

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → E} {r s : ℝ → ℝ} {a : ℝ}

theorem dir_one (f : ℝ → E) : dir 1 f = deriv f := rfl

theorem lift_one (f : ℝ → E) (a : ℝ) : lift 1 f a = trace f a := rfl

theorem trace_linear (L : E →L[ℝ] F) (hf : ContDiffAt ℝ ∞ f a) :
    trace (fun x => L (f x)) a = linear L (trace f a) :=
  lift_linear 1 L hf

theorem trace_product (hr : ContDiffAt ℝ ∞ r a) (hs : ContDiffAt ℝ ∞ s a) :
    trace (fun x => r x * s x) a = product (trace r a) (trace s a) :=
  lift_product 1 hr hs

theorem trace_const (a : ℝ) (u : E) : trace (fun _ => u) a = constant u :=
  Triple.lift_const 1 a u

theorem trace_add (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a) :
    trace (fun x => f x + g x) a = trace f a + trace g a := by
  have h₁ : lift 1 (fun x => -g x) a = - lift 1 g a := by
    simpa only [neg_one_smul] using lift_smul 1 (-1) hg
  simpa only [sub_neg_eq_add,h₁] using lift_sub 1 hf hg.neg

theorem trace_smul (u : ℝ) (hf : ContDiffAt ℝ ∞ f a) :
    trace (fun x => u • f x) a = u • trace f a := lift_smul 1 u hf

theorem trace_constant_mul (u : ℝ) (hr : ContDiffAt ℝ ∞ r a) :
    product (constant u) (trace r a) = trace (fun x => u * r x) a := by
  rw [←trace_const a,trace_product contDiffAt_const hr]

end Triple

open Triple (constant linear product)

def columnJet (b : ℝ) (φ : ℝ → State) (i : Family) (a : ℝ) : Triple State :=
  Triple.trace (fun y => projection b φ i y • column i (background b)) a

theorem trace_compression {φ : ℝ → State} (h : PlaneProfile φ) (b : ℝ) (i : Family) (a : ℝ) :
    product (constant (genuine i (background b))) (Triple.trace (deriv (projection b φ i)) a) =
      Triple.trace (compression (background b) φ i) a :=
  Triple.trace_constant_mul _ (contDiff_infty_iff_deriv.mp (projection_smooth h b i)).2.contDiffAt

theorem trace_correction {φ : ℝ → State} {b : ℝ} (h : PlaneProfile φ)
    (i : Family) (a : ℝ) (hv : ContDiff ℝ ∞ (V₂ b φ i)) :
    product (constant (genuine i (background b))) (Triple.trace (V₂ b φ i) a) +
      product (linear (fderiv ℝ (genuine i) (background b)) (columnJet b φ i a))
        (Triple.trace (deriv (projection b φ i)) a) =
      Triple.trace (Q b φ i) a := by
  have hp : ContDiffAt ℝ ∞ (projection b φ i) a := (projection_smooth h b i).contDiffAt
  have hd : ContDiffAt ℝ ∞ (deriv (projection b φ i)) a :=
    (contDiff_infty_iff_deriv.mp (projection_smooth h b i)).2.contDiffAt
  have hcol : ContDiffAt ℝ ∞ (fun y => projection b φ i y • column i (background b)) a :=
    hp.smul contDiffAt_const
  let L := fderiv ℝ (genuine i) (background b)
  have he : linear L (columnJet b φ i a) =
      Triple.trace (fun y => L (column i (background b)) * projection b φ i y) a := by
    unfold columnJet
    rw [←Triple.trace_linear L hcol]
    simp only [map_smul,smul_eq_mul,mul_comm (L _)]
  rw [Triple.trace_constant_mul _ hv.contDiffAt,he,
    ←Triple.trace_product (contDiffAt_const.mul hp) hd,
    ←Triple.trace_add (contDiffAt_const.mul hv.contDiffAt) ((contDiffAt_const.mul hp).mul hd)]
  rfl

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.trace_correction
