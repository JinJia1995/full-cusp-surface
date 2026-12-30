import MHDFourCusp.HighCollarMotion
import Mathlib.Topology.MetricSpace.Lipschitz

/-! On approach to a candidate restart time, the pressure graph
has a unique left position limit at every label. The time
Lipschitz bound comes from the actual pressure graph speed. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box event)
open TerminalTrace (through)
open scoped Topology

theorem pressure_position_uniform_left_limit {i : Family} {κ R H D c ε : ℝ}
    {B : Box} {g : PressureRows.Chart} {b : ℝ}
    (hSpec : Radius i κ H) (he : 0 < ε) (hu : ε ≤ 1) (hb : B.start < b)
    (heq : g.e = branch i ε)
    (hTube : ∀ s, ∀ hs : s ∈ Ioo B.start b,
      Top.Tube (through B s hs.1.le) g id MHD.rest κ R D c) :
    ∃ x : Top.Cell B → ℝ, Continuous x ∧ TendstoUniformly (fun (s : ℝ) (z : Top.Cell B) => g.Φ (event s z)) x (𝓝[<] b) := by
  classical
  obtain ⟨C,hC,hd⟩ := position_drift_between (R := R) hSpec
  let K : NNReal := ⟨C/ε,div_nonneg hC he.le⟩
  have hL (z : Top.Cell B) : LipschitzOnWith K (fun s => g.Φ (event s z)) (Ioo B.start b) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    rw [Real.dist_eq,Real.dist_eq]
    rcases le_total s t with ht'|ht'
    · have h₁ := hd he hu heq (hTube t ht) s ⟨hs.1.le,ht'⟩ t
        ⟨ht',le_rfl⟩ ⟨z,z.property⟩
      rw [abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr ht'),abs_sub_comm (g.Φ (event s z)) _]
      exact h₁
    · have h₁ := hd he hu heq (hTube s hs) t ⟨ht.1.le,ht'⟩ s
        ⟨ht',le_rfl⟩ ⟨z,z.property⟩
      rw [abs_of_nonneg (sub_nonneg.mpr ht')]
      exact h₁
  choose f hf hEq using fun z => (hL z).extend_real
  have hUniform : TendstoUniformly (fun (s : ℝ) (z : Top.Cell B) => g.Φ (event s z))
      (fun z => f z b) (𝓝[<] b) := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    have hc : ContinuousAt (fun s : ℝ => (K : ℝ)*dist b s) b :=
      continuousAt_const.mul (continuousAt_const.dist continuousAt_id)
    have hh : (K : ℝ)*dist b b < η := by simpa using hη
    filter_upwards [(show ∀ᶠ s in 𝓝[<] b, s ∈ Ioo B.start b from Ioo_mem_nhdsLT hb),
      nhdsWithin_le_nhds (hc.eventually_lt continuousAt_const hh)] with s hs hs' z
    have heqz : g.Φ (event s z) = f z s := hEq z hs
    rw [heqz]
    exact ((hf z).dist_le_mul b s).trans_lt hs'
  refine ⟨fun z => f z b, hUniform.continuous ?_,hUniform⟩
  filter_upwards [(show ∀ᶠ s in 𝓝[<] b, s ∈ Ioo B.start b from Ioo_mem_nhdsLT hb)] with s hs
  apply continuous_iff_continuousAt.mpr
  intro z
  have hg := (hTube s hs).smooth s (right_mem_Icc.mpr hs.1.le) z z.property
  have hc : Continuous (fun z : Top.Cell B => event s z) :=
    Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
  exact hg.graph.continuousAt.comp (f := fun z : Top.Cell B => event s z) hc.continuousAt

theorem pressure_position_left_limit {i : Family} {κ R H D c ε : ℝ}
    {B : Box} {g : PressureRows.Chart} {b : ℝ}
    (hSpec : Radius i κ H) (he : 0 < ε) (hu : ε ≤ 1) (hb : B.start < b)
    (heq : g.e = branch i ε)
    (hTube : ∀ s, ∀ hs : s ∈ Ioo B.start b,
      Top.Tube (through B s hs.1.le) g id MHD.rest κ R D c) :
    ∃ x : Top.Cell B → ℝ, ∀ z : Top.Cell B,
      Tendsto (fun s => g.Φ (event s z)) (𝓝[<] b) (𝓝 (x z)) := by
  obtain ⟨x,_,hx⟩ := pressure_position_uniform_left_limit hSpec he hu hb heq hTube
  exact ⟨x,hx.tendsto_at⟩

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.pressure_position_left_limit
