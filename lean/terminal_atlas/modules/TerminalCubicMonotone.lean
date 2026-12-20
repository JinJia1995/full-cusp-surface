import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace Cusp.TerminalUpgrade

/-- The terminal position is strictly increasing through a cubic critical
point. Indeed the second position derivative changes sign at the center,
so the first position derivative is strictly positive on both punctured sides.
The proof supplies a closed inversion interval inside the given open domain. -/
theorem terminal_strictMono_near_cubic {I : Set ℝ} (hI : IsOpen I)
    {a₀ : ℝ} (ha : a₀ ∈ I) {Φ J J₁ J₂ : ℝ → ℝ}
    (hΦ : ∀ a ∈ I, HasDerivAt Φ (J a) a)
    (hJ : ∀ a ∈ I, HasDerivAt J (J₁ a) a)
    (hJ₁ : ∀ a ∈ I, HasDerivAt J₁ (J₂ a) a)
    (hJ₂ : ContinuousWithinAt J₂ I a₀)
    (h0 : J a₀ = 0) (h1 : J₁ a₀ = 0) (h2 : 0 < J₂ a₀) :
    ∃ l r, l < a₀ ∧ a₀ < r ∧ Icc l r ⊆ I ∧
      ContinuousOn Φ (Icc l r) ∧ StrictMonoOn Φ (Icc l r) := by
  have hn : I ∈ 𝓝 a₀ := hI.mem_nhds ha
  have hp : {x | 0 < J₂ x} ∈ 𝓝 a₀ :=
    (hJ₂.continuousAt hn).eventually (Ioi_mem_nhds h2)
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hn hp)
  let l := a₀ - d / 2
  let r := a₀ + d / 2
  have hl : l < a₀ := by dsimp [l]; linarith
  have hr : a₀ < r := by dsimp [r]; linarith
  have hab (x : ℝ) (hx : x ∈ Icc l r) : x ∈ I ∩ {x | 0 < J₂ x} := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨hlx, hxr⟩ := hx
    dsimp [l, r] at hlx hxr
    constructor <;> linarith
  have hsub : Icc l r ⊆ I := fun x hx => (hab x hx).1
  have leftSub : Icc l a₀ ⊆ Icc l r := Icc_subset_Icc le_rfl hr.le
  have rightSub : Icc a₀ r ⊆ Icc l r := Icc_subset_Icc hl.le le_rfl
  have J₁mono : StrictMonoOn J₁ (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l r)
      (fun x hx => (hJ₁ x (hsub hx)).continuousAt.continuousWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(hJ₁ x (hsub hx')).deriv]
    exact (hab x hx').2
  have hla : a₀ ∈ Icc l a₀ := right_mem_Icc.mpr hl.le
  have hra : a₀ ∈ Icc a₀ r := left_mem_Icc.mpr hr.le
  have Jleft : StrictAntiOn J (Icc l a₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc l a₀)
      (fun x hx => (hJ x (hsub (leftSub hx))).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hJ x (hsub (leftSub (Ioo_subset_Icc_self hx)))).deriv, ← h1]
    exact J₁mono (leftSub (Ioo_subset_Icc_self hx)) (leftSub hla) hx.2
  have Jright : StrictMonoOn J (Icc a₀ r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a₀ r)
      (fun x hx => (hJ x (hsub (rightSub hx))).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hJ x (hsub (rightSub (Ioo_subset_Icc_self hx)))).deriv, ← h1]
    exact J₁mono (rightSub hra) (rightSub (Ioo_subset_Icc_self hx)) hx.1
  have Φcont : ContinuousOn Φ (Icc l r) :=
    fun x hx => (hΦ x (hsub hx)).continuousAt.continuousWithinAt
  have Φleft : StrictMonoOn Φ (Icc l a₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l a₀) (Φcont.mono leftSub)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hΦ x (hsub (leftSub (Ioo_subset_Icc_self hx)))).deriv, ← h0]
    exact Jleft (Ioo_subset_Icc_self hx) hla hx.2
  have Φright : StrictMonoOn Φ (Icc a₀ r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a₀ r) (Φcont.mono rightSub)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hΦ x (hsub (rightSub (Ioo_subset_Icc_self hx)))).deriv, ← h0]
    exact Jright hra (Ioo_subset_Icc_self hx) hx.1
  refine ⟨l, r, hl, hr, hsub, Φcont, ?_⟩
  intro x hx y hy hxy
  by_cases hyl : y ≤ a₀
  · exact Φleft ⟨hx.1, hxy.le.trans hyl⟩ ⟨hy.1, hyl⟩ hxy
  by_cases hxr : a₀ ≤ x
  · exact Φright ⟨hxr, hx.2⟩ ⟨hxr.trans hxy.le, hy.2⟩ hxy
  exact (Φleft ⟨hx.1, le_of_not_ge hxr⟩ hla (lt_of_not_ge hxr)).trans
    (Φright hra ⟨le_of_not_ge hyl, hy.2⟩ (lt_of_not_ge hyl))

#print axioms Cusp.TerminalUpgrade.terminal_strictMono_near_cubic

end Cusp.TerminalUpgrade
