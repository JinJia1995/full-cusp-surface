import Lift
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth dependence of the projected inverse

All coefficients are evaluated in the same space of graph variables.
The inverse on the ambient state space is used only after composing
with P. The hypotheses concern the individual entries of the original
system. No derivative of an inverse is an input.
-/

namespace Cusp.Normal
open Cusp.Column
open scoped ContDiff
noncomputable section

variable {X ι E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SmoothAt (c : X → Coeff ι E) (q : X → Model ι E) (x : X) : Prop where
  J : ContDiffAt ℝ ∞ (fun z => (c z).J) x
  σ : ContDiffAt ℝ ∞ (fun z => (c z).σ) x
  d : ∀ i, ContDiffAt ℝ ∞ (fun z => (c z).d i) x
  M : ContDiffAt ℝ ∞ (fun z => (c z).M) x
  D : ∀ i, ContDiffAt ℝ ∞ (fun z => (c z).D i) x
  R : ContDiffAt ℝ ∞ (fun z => (c z).R) x
  Ri : ∀ i, ContDiffAt ℝ ∞ (fun z => (c z).Ri i) x
  V : ContDiffAt ℝ ∞ (fun z => (c z).V) x
  ℓ : ContDiffAt ℝ ∞ (fun z => (c z).ℓ) x
  W : ∀ i, ContDiffAt ℝ ∞ (fun z => (q z).W i) x
  RU : ContDiffAt ℝ ∞ (fun z => (q z).RU) x
  L : ContDiffAt ℝ ∞ (fun z => (q z).L) x
  MU : ContDiffAt ℝ ∞ (fun z => (q z).MU) x
  DU : ∀ i, ContDiffAt ℝ ∞ (fun z => (q z).DU i) x

variable {c : X → Coeff ι E} {q : X → Model ι E} {x : X}

theorem SmoothAt.proj (h : SmoothAt c q x) :
    ContDiffAt ℝ ∞ (fun z => (c z).P) x :=
  (contDiffAt_const (c := ContinuousLinearMap.id ℝ E)).sub (h.ℓ.smulRight h.R)

theorem SmoothAt.transverse (h : SmoothAt c q x) (i : ι) :
    ContDiffAt ℝ ∞ (fun z => (c z).C i) x :=
  (h.D i).add ((h.d i).smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ E)))

theorem SmoothAt.lift (h : SmoothAt c q x) :
    ContDiffAt ℝ ∞ (fun z => Normal.lift (c z)) x :=
  (((h.proj.clm_comp h.M).clm_comp h.proj).add ((h.J.mul h.σ).smul h.proj)).add
    ((contDiffAt_const (c := ContinuousLinearMap.id ℝ E)).sub h.proj)

variable [FiniteDimensional ℝ E]

theorem SmoothAt.inv (h : SmoothAt c q x) (hi : (Normal.lift (c x)).IsInvertible) :
    ContDiffAt ℝ ∞ (fun z => (Normal.lift (c z)).inverse) x := by
  letI := FiniteDimensional.complete ℝ E
  exact hi.contDiffAt_map_inverse.comp x h.lift

theorem SmoothAt.extended (h : SmoothAt c q x) (hh : Gap (c x)) :
    ContDiffAt ℝ ∞ (fun z => Normal.extended (c z)) x :=
  (h.inv hh.lift_invertible).clm_comp h.proj

/-- Even at J = 0 no inverse of J enters the regularity assertion. -/
theorem SmoothAt.at_zero (h : SmoothAt c q x) {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hn : Inverse.Normal (c x).ℓ.toLinearMap (c x).R (c x).M.toLinearMap B)
    (hj : (c x).J = 0) :
    ContDiffAt ℝ ∞ (fun z => Normal.extended (c z)) x :=
  (h.inv (lift_at_zero hn hj).1).clm_comp h.proj

/-- Fixed compact neighborhoods give operator bounds at every order.
The compact set can include states with zero spacing. -/
theorem inverse_bounds {K : Set X} (hk : IsCompact K)
    (hs : ∀ x ∈ K, SmoothAt c q x) (hg : ∀ x ∈ K, Gap (c x)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ n (fun z => extended (c z)) x‖ ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ n (fun z => extended (c z))) K := by
    intro y hy
    have hx := (hs y hy).extended (hg y hy)
    have hx' : ContDiffAt ℝ (n : ℕ) (fun z => extended (c z)) y :=
      contDiffAt_infty.mp hx n
    exact (hx'.iteratedFDeriv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨max C 0,le_max_right _ _,fun y hy => (hC y hy).trans (le_max_left _ _)⟩

end
end Cusp.Normal
