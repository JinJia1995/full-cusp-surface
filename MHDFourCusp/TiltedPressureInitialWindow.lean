import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! On the cut itself, padding is supplied by pressure labels. The
pressure-slope lower bound on the whole physical window comes from an
upper bound for the spacing, including at the padded endpoints. -/
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace MHDFourCusp.TiltedPressureBracket

theorem initial_window (X P : ℝ → ℝ) (l r c M : ℝ)
    (hlr : l < r) (hM : 0 < M)
    (hX : ∀ a ∈ Icc l r, DifferentiableAt ℝ X a ∧ 0 < deriv X a ∧ deriv X a ≤ M)
    (hP : ∀ a ∈ Icc l r, DifferentiableAt ℝ P (X a))
    (htrace : ∀ a ∈ Icc l r, (fun b => P (X b)) =ᶠ[𝓝 a] fun b => b+c) :
    X l < X r ∧ P (X l) = l+c ∧ P (X r) = r+c ∧
      ∀ x ∈ Icc (X l) (X r), 1/M ≤ deriv P x := by
  have hc : ContinuousOn X (Icc l r) :=
    fun a ha => (hX a ha).1.continuousAt.continuousWithinAt
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc l r) hc (by
    intro a ha
    rw [interior_Icc] at ha
    exact (hX a (Ioo_subset_Icc_self ha)).2.1)
  have hl := left_mem_Icc.mpr hlr.le
  have hr := right_mem_Icc.mpr hlr.le
  refine ⟨hmono hl hr hlr,(htrace l hl).self_of_nhds,(htrace r hr).self_of_nhds,?_⟩
  intro x hx
  obtain ⟨a,ha,heq⟩ := intermediate_value_Icc hlr.le hc hx
  subst x
  have hd := ((hP a ha).hasDerivAt.comp a (hX a ha).1.hasDerivAt).deriv
  change deriv (fun b => P (X b)) a = _ at hd
  have h1 : HasDerivAt (fun b : ℝ => b+c) 1 a := (hasDerivAt_id a).add_const c
  rw [(htrace a ha).deriv_eq,h1.deriv] at hd
  have hpos : 0 ≤ deriv P (X a) := by
    by_contra! hn
    have hh := mul_neg_of_neg_of_pos hn (hX a ha).2.1
    linarith only [hh,hd]
  have hm := mul_le_mul_of_nonneg_left (hX a ha).2.2 hpos
  exact (div_le_iff₀ hM).mpr (hd.trans_le hm)

end MHDFourCusp.TiltedPressureBracket
#print axioms MHDFourCusp.TiltedPressureBracket.initial_window
