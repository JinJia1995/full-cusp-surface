import FriedrichsCylinderLimitC1

namespace Cusp.LocalConstruction
open Set Strip Filter
open scoped ContDiff Topology
noncomputable section
variable {p q : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stabilization on nested spatial strips defines a smooth field on
the entire original time strip. Only exact localized solutions are
patched; no smoothing-radius representatives are used here. -/
theorem patch_stable_cylinder
    (s : Set ℝ) (hs : IsOpen s)
    (V : ℕ → ℝ × Cylinder3 p q → E)
    (hV : ∀ n, ContDiffOn ℝ ∞ (fun z : ℝ × Point 2 => V n (z.1,cover3 z.2)) (s ×ˢ univ))
    (hstable : ∀ n m : ℕ, n ≤ m → ∀ t ∈ s, ∀ x : Cylinder3 p q, |x.1| < n → V m (t,x) = V n (t,x)) :
    ∃ U : ℝ × Cylinder3 p q → E,
      ContDiffOn ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)) (s ×ˢ univ) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ s → ∀ x : Cylinder3 p q, |x.1| < n → U (t,x) = V n (t,x)) ∧
      ∀ t ∈ s, ∀ x : Point 2, ∀ n : ℕ, |x 0| < n →
        (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)) =ᶠ[𝓝 (t,x)]
          (fun z : ℝ × Point 2 => V n (z.1,cover3 z.2)) := by
  let n₀ (x : Cylinder3 p q) : ℕ := Nat.find (exists_nat_gt |x.1|)
  have hn (x : Cylinder3 p q) : |x.1| < n₀ x := Nat.find_spec (exists_nat_gt |x.1|)
  let U := fun z : ℝ × Cylinder3 p q => V (n₀ z.2) z
  have hU (n : ℕ) (t : ℝ) (ht : t ∈ s) (x : Cylinder3 p q) (hx : |x.1| < n) :
      U (t,x) = V n (t,x) :=
    (hstable (n₀ x) (max (n₀ x) n) (le_max_left _ _) t ht x (hn x)).symm.trans
      (hstable n (max (n₀ x) n) (le_max_right _ _) t ht x hx)
  have hloc (t : ℝ) (ht : t ∈ s) (x : Point 2) (n : ℕ) (hx : |x 0| < n) :
      (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)) =ᶠ[𝓝 (t,x)]
        (fun z : ℝ × Point 2 => V n (z.1,cover3 z.2)) := by
    have hC : Continuous (fun z : ℝ × Point 2 => |z.2 0|) :=
      ((continuous_apply 0).comp continuous_snd).abs
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (show ∀ᶠ w in 𝓝 t, w ∈ s from hs.mem_nhds ht),
      hC.continuousAt.eventually_lt continuousAt_const hx] with z hzt hzx
    exact hU n z.1 hzt (cover3 z.2) hzx
  refine ⟨U,?_,hU,hloc⟩
  rintro ⟨t,x⟩ h
  have ht : t ∈ s := h.1
  let n := n₀ (cover3 x)
  have hx : |x 0| < n := hn (cover3 x)
  have he := hloc t ht x n hx
  have hv := (hV n (t,x) h).contDiffAt ((hs.prod isOpen_univ).mem_nhds h)
  exact (hv.congr_of_eventuallyEq he).contDiffWithinAt

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.patch_stable_cylinder
