import SpacingLimit
import SharedClosure

/-!
# A maximal interval contained in a reference chart

The upper time estimate excludes the far end of the chart. Only then
do we use the continuation implication to rule out uniform separation.
The upper and lower time estimates need not use the same label.
-/
namespace Cusp.StripNorm.SpacingPath
open Set Filter
open scoped Topology
noncomputable section
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ} {t₀ T Tmax tstar c err : ℝ}

theorem time_contact (p : SpacingPath J μ t₀ T c)
    (room : err < c*(Tmax-tstar))
    (extend : (∃ j : ℝ, 0 < j ∧ ∀ s ∈ Ico t₀ T, j ≤ μ s) → Tmax ≤ T)
    (bracket : ∀ s ∈ Ico t₀ T, c*(s-tstar) ≤ err ∧ c*(tstar-s) ≤ μ s + err) :
    T < Tmax ∧ |T-tstar| ≤ err/c ∧
    ∃ G : Ω → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      ∃ z, G z = 0 ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ μ s ∧ μ s ≤ J s z ∧ J s z ≤ ((1+1/20)*c)*(T-s) := by
  have hc := p.speed
  have late : T ≤ tstar + err/c := by
    apply (isLUB_Ico p.before).2
    intro v hv
    have h : v - tstar ≤ err/c :=
      (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact (bracket v hv).1)
    linarith only [h]
  have hT : T < Tmax := by
    have h : err/c < Tmax-tstar := (div_lt_iff₀ hc).mpr (by rw [mul_comm]; exact room)
    linarith only [late,h]
  have gap : ¬ ∃ j : ℝ, 0 < j ∧ ∀ s ∈ Ico t₀ T, j ≤ μ s :=
    fun pos => (not_le.mpr hT) (extend pos)
  have loss (δ : ℝ) (hd : 0 < δ) : ∃ v : Ico t₀ T, μ v < δ := by
    apply Classical.byContradiction
    intro no
    refine gap ⟨δ,hd,?_⟩
    intro s hs
    exact le_of_not_gt (fun hlt => no ⟨⟨s,hs⟩,hlt⟩)
  have lub : IsLUB (Set.range (fun v : Ico t₀ T => (v : ℝ))) T := by
    rw [Subtype.range_coe]
    exact isLUB_Ico p.before
  exact ⟨hT,lifetime_bracket (m := fun v : Ico t₀ T => μ v) hc lub loss
    (fun v => bracket v v.property),p.contact gap⟩

end
end Cusp.StripNorm.SpacingPath
