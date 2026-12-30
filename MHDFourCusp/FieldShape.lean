import MHDFourCusp.OrderScalarPair

/-!
# Even pressure profiles with a unique nondegenerate minimum of the derivative
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

/-- Only the shape of the slope matters for the leading comparison. -/
structure Shape (V : ℝ → ℝ) (q : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  compact : HasCompactSupport V
  even : ∀ t, V (-t) = V t
  pos : 0 < q
  strict : ∀ x, x ≠ q → deriv V q < deriv V x
  third : 0 < deriv (deriv (deriv V)) q

def strength (V : ℝ → ℝ) (q : ℝ) := -deriv V q

def label (q : ℝ) (i : Family) := i.sign * q

def pulse (V : ℝ → ℝ) := Prescribed.pair V 0

variable {V : ℝ → ℝ} {q : ℝ}

theorem bump : Shape Bump.ψ Bump.q := by
  refine ⟨Bump.smooth,Bump.compact,Bump.even,Bump.q_pos,?_,Bump.third_q_pos⟩
  intro x hx
  rw [Bump.deriv_q]
  exact Bump.deriv_min hx

theorem Shape.plane (h : Shape V q) : PlaneProfile (pulse V) :=
  Prescribed.pair_plane h.smooth contDiff_const h.compact (by simp [HasCompactSupport,tsupport])

theorem Shape.odd (h : Shape V q) (x : ℝ) : deriv V (-x) = -deriv V x := by
  have e := deriv_comp_neg V x
  rw [show (fun x => V (-x)) = V from funext h.even] at e
  linarith only [e]

theorem Shape.amplitude (h : Shape V q) : 0 < strength V q := by
  have e := h.odd 0
  rw [neg_zero] at e
  unfold strength
  linarith only [e,h.strict 0 h.pos.ne]

theorem Shape.third_left (h : Shape V q) :
    deriv (deriv (deriv V)) (-q) < 0 := by
  have even (x : ℝ) : deriv (deriv V) (-x) = deriv (deriv V) x := by
    have e := deriv_comp_neg (deriv V) x
    simp only [h.odd,deriv.neg] at e
    linarith only [e]
  have e := deriv_comp_neg (deriv (deriv V)) q
  rw [show (fun x => deriv (deriv V) (-x)) = deriv (deriv V) from funext even] at e
  linarith only [e,h.third]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.bump
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.plane
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.odd
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.amplitude
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.third_left
