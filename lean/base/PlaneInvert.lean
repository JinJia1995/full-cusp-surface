import ConeBox
import Localize
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Selecting the initial label inverse

The inverse is smooth on an open neighborhood where the original
derivative stays positive. A smooth cutoff then extends its germ
to the entire line. Only the germ enters the two inverse identities.
-/
namespace Cusp.SimpleWave
open Set Filter
open scoped ContDiff Topology
noncomputable section

theorem invert_label {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : f x₀ = 0) (hp : 0 < deriv f x₀) :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧ ξ 0 = x₀ ∧
      (∀ᶠ a in 𝓝 (0 : ℝ), f (ξ a) = a ∧ deriv ξ a = 1 / deriv f (ξ a) ∧
        0 < deriv ξ a) ∧
      (∀ᶠ x in 𝓝 x₀, ξ (f x) = x) := by
  have hd (x : ℝ) : HasDerivAt f (deriv f x) x :=
    ((contDiff_infty_iff_fderiv.mp hf).1 x).hasDerivAt
  have hs : HasStrictDerivAt f (deriv f x₀) x₀ := hf.hasStrictDerivAt (by simp)
  have hi := hs.hasStrictFDerivAt_equiv hp.ne'
  let P := hi.toPartialHomeomorph f
  have hx : x₀ ∈ P.source := hi.mem_toPartialHomeomorph_source
  have ht : (0 : ℝ) ∈ P.target := by
    rw [← hz]
    exact P.map_source hx
  have hzero : P.symm 0 = x₀ := by
    rw [← hz]
    exact P.left_inv hx
  have hc : ContinuousAt (fun a => deriv f (P.symm a)) 0 :=
    (hf.continuous_deriv (by simp)).continuousAt.comp (P.continuousAt_symm ht)
  have good : {a : ℝ | a ∈ P.target ∧ 0 < deriv f (P.symm a)} ∈ 𝓝 0 := by
    have pos : 0 < deriv f (P.symm 0) := by rw [hzero]; exact hp
    filter_upwards [P.open_target.mem_nhds ht,hc.eventually (lt_mem_nhds pos)]
      with a ha hp'
    exact ⟨ha,hp'⟩
  obtain ⟨U,hU,hopen,hu⟩ := mem_nhds_iff.mp good
  have smooth : ContDiffOn ℝ ∞ P.symm U := by
    intro a ha
    obtain ⟨hta,hpa⟩ := hU ha
    exact (P.contDiffAt_symm_deriv hpa.ne' hta (hd (P.symm a))
      (hf.contDiffAt (x := P.symm a))).contDiffWithinAt
  obtain ⟨ξ,hξ,agree⟩ := Localize.extend (K := {(0 : ℝ)}) isCompact_singleton
    hopen (singleton_subset_iff.mpr hu) smooth
  have germ := agree 0 (mem_singleton _)
  refine ⟨ξ,hξ,germ.eq_of_nhds.trans hzero,?_,?_⟩
  · filter_upwards [hopen.mem_nhds hu,germ.eventuallyEq_nhds] with a ha he
    obtain ⟨hta,hpa⟩ := hU ha
    have rate : deriv P.symm a = (deriv f (P.symm a))⁻¹ :=
      (P.hasDerivAt_symm hta hpa.ne' (hd (P.symm a))).deriv
    rw [he.deriv_eq,he.eq_of_nhds,rate,one_div]
    exact ⟨P.right_inv hta,rfl,inv_pos.mpr hpa⟩
  · have eq : ξ =ᶠ[𝓝 (f x₀)] P.symm := by rw [hz]; exact germ
    filter_upwards [P.open_source.mem_nhds hx,hf.continuous.continuousAt.eventually eq]
      with x hxs he
    exact he.trans (P.left_inv hxs)

end
end Cusp.SimpleWave
