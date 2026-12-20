import FriedrichsTimeExtension
import FriedrichsCylinderSection

namespace Cusp.LocalConstruction
open Set Filter Strip
open scoped ContDiff Topology
noncomputable section
variable {p q : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X" => (Cylinder3 p q)

theorem extend_exact_quotient_time (U : ℝ × X → E) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)) (Ioo (-ρ) ρ ×ˢ univ)) :
    ∃ V : ℝ × X → E,
      ContDiff ℝ ∞ (fun z : ℝ × Point 2 => V (z.1,cover3 z.2)) ∧
      (∀ t ∈ Icc (-(ρ/4)) (ρ/4), ∀ x, V (t,x) = U (t,x)) ∧
      ∀ z : ℝ × Point 2, z.1 ∈ Ioo (-(ρ/4)) (ρ/4) →
        fderiv ℝ (fun z : ℝ × Point 2 => V (z.1,cover3 z.2)) z =
        fderiv ℝ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)) z := by
  obtain ⟨h,hh,hRange,hId⟩ := smooth_time_retraction_quarter hρ
  let V := fun z : ℝ × X => U (h z.1,z.2)
  let G := fun z : ℝ × Point 2 => (h z.1,z.2)
  have hG : ContDiff ℝ ∞ G := (hh.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨V,contDiffOn_univ.mp (hg.comp hG.contDiffOn (fun z _ => ⟨hRange z.1,mem_univ _⟩)),
    fun t ht x => by simp [V,hId t ht],?_⟩
  intro z hz
  apply Filter.EventuallyEq.fderiv_eq
  have hn : ∀ᶠ y : ℝ × Point 2 in 𝓝 z, y.1 ∈ Ioo (-(ρ/4)) (ρ/4) :=
    continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hz)
  exact hn.mono (fun y hy => by simp [V,hId y.1 (Ioo_subset_Icc_self hy)])

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.extend_exact_quotient_time
