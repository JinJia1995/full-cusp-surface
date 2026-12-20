import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace Cusp.TerminalUpgrade

/-- A continuous strictly increasing terminal position on a closed interval
has a local inverse at each interior label, even when its derivative is zero.
The inverse is continued by the central label outside the guaranteed range. -/
theorem terminal_inverse_selector {Φ : ℝ → ℝ} {l a₀ r : ℝ}
    (hl : l < a₀) (hr : a₀ < r)
    (hc : ContinuousOn Φ (Icc l r)) (hm : StrictMonoOn Φ (Icc l r)) :
    ∃ a : ℝ → ℝ, (∀ h, a h ∈ Icc l r) ∧ Tendsto a (𝓝 0) (𝓝 a₀) ∧
        ∀ᶠ h in 𝓝 (0 : ℝ), h = Φ (a h) - Φ a₀ := by
  classical
  have hlr : l ≤ r := hl.le.trans hr.le
  have hchoose (h : ℝ) (hh : Φ a₀ + h ∈ Ioo (Φ l) (Φ r)) :
      ∃ q ∈ Icc l r, Φ q = Φ a₀ + h :=
    intermediate_value_Icc hlr hc ⟨hh.1.le, hh.2.le⟩
  have ha₀ : a₀ ∈ Icc l r := ⟨hl.le, hr.le⟩
  let a (h : ℝ) : ℝ :=
    if hh : Φ a₀ + h ∈ Ioo (Φ l) (Φ r) then (hchoose h hh).choose else a₀
  have ha (h : ℝ) : a h ∈ Icc l r := by
    unfold a
    split
    · rename_i hh
      exact (hchoose h hh).choose_spec.1
    · exact ha₀
  have hcalc (h : ℝ) (hh : Φ a₀ + h ∈ Ioo (Φ l) (Φ r)) : Φ (a h) = Φ a₀ + h := by
    simp only [a, dif_pos hh]
    exact (hchoose h hh).choose_spec.2
  have hlim : Tendsto (fun h : ℝ => Φ a₀ + h) (𝓝 0) (𝓝 (Φ a₀)) := by
    simpa using (continuous_const.add continuous_id).continuousAt.tendsto (x := (0 : ℝ))
  have hmem :
      ∀ᶠ h in 𝓝 (0 : ℝ), Φ a₀ + h ∈ Ioo (Φ l) (Φ r) :=
    hlim.eventually (Ioo_mem_nhds (hm (left_mem_Icc.mpr hlr) ha₀ hl)
      (hm ha₀ (right_mem_Icc.mpr hlr) hr))
  refine ⟨a, ha, Metric.tendsto_nhds.mpr ?_, hmem.mono ?_⟩
  · intro ε hε
    let δ := min (ε / 2) (min ((a₀ - l) / 2) ((r - a₀) / 2))
    have hd : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
    have hde : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    have hdl : δ ≤ (a₀ - l) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hdr : δ ≤ (r - a₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hlo : a₀ - δ ∈ Icc l r := ⟨by linarith, by linarith⟩
    have hhi : a₀ + δ ∈ Icc l r := ⟨by linarith, by linarith⟩
    have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), Φ a₀ + h ∈ Ioo (Φ (a₀ - δ)) (Φ (a₀ + δ)) :=
      hlim.eventually (Ioo_mem_nhds (hm hlo ha₀ (by linarith)) (hm ha₀ hhi (by linarith)))
    filter_upwards [hnear, hmem] with h hhh hh
    rw [← hcalc h hh] at hhh
    have hleft := (hm.lt_iff_lt hlo (ha h)).mp hhh.1
    have hright := (hm.lt_iff_lt (ha h) hhi).mp hhh.2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro h hh
    rw [hcalc h hh]
    ring

#print axioms Cusp.TerminalUpgrade.terminal_inverse_selector

end Cusp.TerminalUpgrade
