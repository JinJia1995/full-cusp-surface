import MHDFourCusp.GeneralInitialJets

/-!
# Parameter-dependent composition of real jets
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fixed {F : ℝ → E} (h : ContDiff ℝ ∞ F) :
    LabelJets (fun _ : I => F) :=
  ⟨fun _ => h,fun n => ((contDiff_infty.mp h n).continuous_iteratedDeriv n le_rfl).comp
    continuous_snd⟩

/-- The outer function varies with the profile. The differentiation
variable is the field coordinate, never the compact parameter. -/
theorem compose {F : I → ℝ → E} {f : I → ℝ → ℝ}
    (h : LabelJets F) (g : LabelJets f) :
    LabelJets (fun i => F i ∘ f i) := by
  refine ⟨fun i => (h.1 i).comp (g.1 i),fun n => ?_⟩
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have e (i : I) (x : ℝ) :
      iteratedDeriv n (F i ∘ f i) x =
        ∑ c : OrderedFinpartition n, iteratedFDeriv ℝ c.length (F i) (f i x)
          (fun j => iteratedDeriv (c.partSize j) (f i) x) := by
    simp only [iteratedDeriv,iteratedFDeriv_comp (h.1 i).contDiffAt (g.1 i).contDiffAt hn]
    simp [FormalMultilinearSeries.taylorComp,ftaylorSeries,
      OrderedFinpartition.applyOrderedFinpartition_apply,Function.comp_def]
  simp_rw [e,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  apply continuous_finset_sum
  intro c _
  exact (continuous_finset_prod _ fun j _ => g.2 (c.partSize j)).smul
    ((h.2 c.length).comp (continuous_fst.prodMk g.joint))

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.fixed
#print axioms MHDFourCusp.MHD.General.SingleBump.compose
