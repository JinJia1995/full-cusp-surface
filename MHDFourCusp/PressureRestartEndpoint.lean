import MHDFourCusp.PrefixRestartRange
import MHDFourCusp.PrefixPressureGauge
import MHDFourCusp.CollarChartPullback
import MHDFourCusp.EntranceCellSpectrum

/-! At a limiting point of a positive-spacing pressure graph, the
physical label is the same and the longitudinal label derivative
is bounded away from zero. These are the hypotheses for restarting
the local pressure inverse at the limiting point. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord Regional ClockVariation
open MHD.CartesianEnergy (perturbedProblem)
open PressureRows (Chart D db dy label input jetAt pressureX forward)
open PressureEnergy (Box event)
open TerminalTrace (through)
open scoped ContDiff Topology

theorem endpoint_pressure_level {P : FullBoundary.Problem 2 State}
    {B : Box} {g : PressureRows.Chart} {u : Development P} (hU : Greatest u)
    {b j r R D₁ c : ℝ} (hB : 0 < B.start) (hb : B.start < b) (hj : 0 < j)
    (hPhys : ∀ s ∈ Ioo B.start b, s ∈ physicalPrefixes P B g)
    (hTube : ∀ s, ∀ hs : s ∈ Ioo B.start b,
      Top.Tube (through B s hs.1.le) g id MHD.rest r R D₁ c)
    (hFloor : ∀ s, ∀ hs : s ∈ Ioo B.start b, j ≤ Top.μ (through B s hs.1.le) g s)
    {z : PressureEnergy.Space} (hz : z ∈ Icc B.lo B.hi)
    {p : Point} (hLimit : Tendsto (fun s => g.graph (event s z)) (𝓝[<] b) (𝓝 p))
    (hSmooth : ContDiffAt ℝ ∞ u.sol p) :
    let c₀ := g.e.ℓ (g.U (event B.start B.lo)) - label (event B.start B.lo)
    g.e.ℓ (u.sol p) = z 0+c₀ ∧ g.e.ℓ (D db u.sol p) ∈ Icc 1 j⁻¹ := by
  intro c₀
  have hTime : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo B.start b := Ioo_mem_nhdsLT hb
  have hLabel (t : ℝ) : label (event t z) = z 0 := by
    rw [ClockVariation.space_event]
    exact FullAtlas.long_event _ _ _
  have hSame : ∀ᶠ s in 𝓝[<] b, g.e.ℓ (u.sol (g.graph (event s z))) = z 0+c₀ := by
    filter_upwards [hTime] with s hs
    have ht := right_mem_Icc.mpr hs.1.le
    have hp := (physical_prefix_representation (hPhys s hs) hU (hB.trans hs.1) ht hz).2.1
    rw [← hp.self_of_nhds]
    obtain ⟨c',hc'⟩ := (hTube s hs).toStrip.fixed_gauge
    have hv := (hc' B.start (left_mem_Icc.mpr hs.1.le) B.lo (left_mem_Icc.mpr B.sides)).self_of_nhds
    have eqc : c' = c₀ := by dsimp only [c₀]; rw [hv]; ring
    change g.e.ℓ (g.U (event s z)) = z 0+c₀
    rw [(hc' s ht z hz).self_of_nhds,hLabel,eqc]
  have hcont : ContinuousAt (fun q => g.e.ℓ (u.sol q)) p :=
    g.e.ℓ.continuous.continuousAt.comp hSmooth.continuousAt
  have hlim := hcont.tendsto.comp hLimit
  have hVal : g.e.ℓ (u.sol p) = z 0+c₀ :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hSame.mono fun _ hs => hs.symm))
  refine ⟨hVal,?_⟩
  have hJ : ∀ᶠ s in 𝓝[<] b,
      g.e.ℓ (D db u.sol (g.graph (event s z))) ∈ Icc 1 j⁻¹ := by
    filter_upwards [hTime] with s hs
    have ht := right_mem_Icc.mpr hs.1.le
    have tube := hTube s hs
    have hp := (physical_prefix_representation (hPhys s hs) hU (hB.trans hs.1) ht hz).2.1
    have heq : D db u.sol (g.graph (event s z)) = D db g.u (g.graph (event s z)) := by
      rw [D,D,hp.fderiv_eq.symm]
    have hS := tube.smooth s ht z hz
    have hj₁ := tube.upper s ht z hz
    have hj₀ := (hFloor s hs).trans (tube.toStrip.lower ht hz)
    rw [heq]
    change g.normalLabel (g.graph (event s z)) ∈ Icc 1 j⁻¹
    rw [g.normalLabel_inv hS.valid]
    exact ⟨(one_le_inv₀ hS.valid.positive).mpr hj₁,
      (inv_le_inv₀ hS.valid.positive hj).mpr hj₀⟩
  have hct : ContinuousAt (fun q => g.e.ℓ (D db u.sol q)) p :=
    g.e.ℓ.continuous.continuousAt.comp
      (((hSmooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt)
  exact isClosed_Icc.mem_of_tendsto (hct.tendsto.comp hLimit) hJ

private theorem input_eq_of_valid {g : PressureRows.Chart} {z : Point} (h : g.Valid z) :
    input g.e.ℓ (jetAt g.u (g.graph z)) = g.args z := by
  refine Prod.ext rfl (funext fun i => ?_)
  have hh := g.graphSlope_eq h (dy i)
  rw [PressureRows.label_y,sub_zero] at hh
  simpa [input,PressureRows.tilt,PressureRows.pressureY,pressureX,jetAt,D,
    PressureRows.Chart.graphSlope,PressureRows.Chart.normalLabel,PressureRows.label_y] using hh

theorem endpoint_pressure_patch_with_input {i : Family} {κ H R D₁ ε c : ℝ}
    {B : Box} {g : PressureRows.Chart} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} (hU : Greatest u)
    {b j : ℝ} (hSpec : Radius i κ H) (he : 0 < ε) (heq : g.e = branch i ε)
    (hB : 0 < B.start) (hb : B.start < b) (hj : 0 < j)
    (hPhys : ∀ s ∈ Ioo B.start b, s ∈ physicalPrefixes (perturbedProblem ε ξ) B g)
    (hTube : ∀ s, ∀ hs : s ∈ Ioo B.start b,
      Top.Tube (through B s hs.1.le) g id MHD.rest κ R D₁ c)
    (hFloor : ∀ s, ∀ hs : s ∈ Ioo B.start b, j ≤ Top.μ (through B s hs.1.le) g s)
    {z : PressureEnergy.Space} (hz : z ∈ Icc B.lo B.hi) (x : ℝ)
    (hLimit : Tendsto (fun s => g.graph (event s z)) (𝓝[<] b)
      (𝓝 (event b z+(x-label (event b z)) • db)))
    (hp : event b z+(x-label (event b z)) • db ∈ u.dom)
    (hSmooth : ContDiffAt ℝ ∞ u.sol (event b z+(x-label (event b z)) • db)) :
    let p := event b z+(x-label (event b z)) • db
    let c₀ := g.e.ℓ (g.U (event B.start B.lo)) - label (event B.start B.lo)
    input g.e.ℓ (jetAt u.sol p) ∈ Metric.closedBall (MHD.rest,0) κ ∧
    ∃ φ : Divergence.Scalar,
      (PressureRows.Chart.mk u.sol φ g.e).Patch c₀ p ∧
      forward u.sol g.e.ℓ c₀ p = event b z ∧ ContDiffAt ℝ ∞ φ (event b z) := by
  intro p c₀
  obtain ⟨hVal,hDeriv⟩ := endpoint_pressure_level hU hB hb hj hPhys hTube hFloor hz hLimit hSmooth
  have hpX : 0 < pressureX g.e.ℓ (jetAt u.sol p) := zero_lt_one.trans_le hDeriv.1
  have hIn : input g.e.ℓ (jetAt u.sol p) ∈ Metric.closedBall (MHD.rest,0) κ := by
    have hC : ContinuousAt (fun q => input g.e.ℓ (jetAt u.sol q)) p :=
      (PressureRows.input_continuous hpX.ne').comp
        (hSmooth.continuousAt.prodMk_nhds (hSmooth.fderiv_right (m := ∞) (by simp)).continuousAt)
    have hArgs : ∀ᶠ s in 𝓝[<] b,
        input g.e.ℓ (jetAt u.sol (g.graph (event s z))) ∈
          Metric.closedBall (MHD.rest,0) κ := by
      filter_upwards [(show ∀ᶠ s in 𝓝[<] b, s ∈ Ioo B.start b from Ioo_mem_nhdsLT hb)] with s hs
      have ht := right_mem_Icc.mpr hs.1.le
      have hh := hTube s hs
      have hp := (physical_prefix_representation (hPhys s hs) hU (hB.trans hs.1) ht hz).2.1
      have hjet : jetAt u.sol (g.graph (event s z)) = jetAt g.u (g.graph (event s z)) :=
        Prod.ext hp.self_of_nhds.symm hp.fderiv_eq.symm
      rw [hjet,input_eq_of_valid (hh.smooth s ht z hz).valid]
      exact hh.close s ht z hz
    exact Metric.isClosed_closedBall.mem_of_tendsto (hC.tendsto.comp hLimit) hArgs
  have hReg : ∀ᶠ v in 𝓝 (input g.e.ℓ (jetAt u.sol p)), g.e.Regular v := by
    have h2 : input g.e.ℓ (jetAt u.sol p) ∈ Metric.ball (MHD.rest,0) (2*κ) :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hIn).trans_lt (by linarith only [hSpec.pos]))
    filter_upwards [Metric.isOpen_ball.mem_nhds h2] with v hv
    rw [heq]
    exact ((hSpec.spectral (Metric.mem_ball.mp hv).le).scale he).regular
  have ht : 0 < Cartesian.time 2 p := by
    dsimp only [p]
    rw [map_add,map_smul,show Cartesian.time 2 db = 0 from by
      simp [db,Divergence.dx,Cartesian.time,Cartesian.e],smul_zero,add_zero,
      ClockVariation.space_event,FullAtlas.time_event]
    exact hB.trans hb
  have hSol : ∀ᶠ q in 𝓝 p, Divergence.SolvesAt u.sol q := by
    filter_upwards [u.nhds_of_pos hp ht,
      (isOpen_lt continuous_const (Cartesian.time 2).continuous).mem_nhds ht] with q hq hqt
    refine ⟨u.safe hq,?_⟩
    rw [MHD.residual_split]
    exact u.solves q hq hqt
  have hForward : forward u.sol g.e.ℓ c₀ p = event b z := by
    have hlabel : label (event b z) = z 0 := by
      rw [ClockVariation.space_event]
      exact FullAtlas.long_event _ _ _
    have hlabel' : label p = x := by
      dsimp only [p]
      rw [map_add,map_smul,PressureRows.label_b,smul_eq_mul,mul_one]
      ring
    unfold forward
    rw [hVal,add_sub_cancel_right,hlabel',← hlabel]
    dsimp only [p]
    rw [add_assoc,← add_smul,sub_add_sub_cancel,sub_self,zero_smul,add_zero]
  obtain ⟨φ,hpatch,hs⟩ :=
    PressureRows.Chart.patch_of_smooth (n := ∞) g.e c₀ (by decide) hSmooth hSol hpX hReg
  exact ⟨hIn,φ,hpatch,hForward,hForward ▸ hs⟩

theorem endpoint_pressure_patch {i : Family} {κ H R D₁ ε c : ℝ}
    {B : Box} {g : PressureRows.Chart} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} (hU : Greatest u)
    {b j : ℝ} (hSpec : Radius i κ H) (he : 0 < ε) (heq : g.e = branch i ε)
    (hB : 0 < B.start) (hb : B.start < b) (hj : 0 < j)
    (hPhys : ∀ s ∈ Ioo B.start b, s ∈ physicalPrefixes (perturbedProblem ε ξ) B g)
    (hTube : ∀ s, ∀ hs : s ∈ Ioo B.start b,
      Top.Tube (through B s hs.1.le) g id MHD.rest κ R D₁ c)
    (hFloor : ∀ s, ∀ hs : s ∈ Ioo B.start b, j ≤ Top.μ (through B s hs.1.le) g s)
    {z : PressureEnergy.Space} (hz : z ∈ Icc B.lo B.hi) (x : ℝ)
    (hLimit : Tendsto (fun s => g.graph (event s z)) (𝓝[<] b)
      (𝓝 (event b z+(x-label (event b z)) • db)))
    (hp : event b z+(x-label (event b z)) • db ∈ u.dom)
    (hSmooth : ContDiffAt ℝ ∞ u.sol (event b z+(x-label (event b z)) • db)) :
    let p := event b z+(x-label (event b z)) • db
    let c₀ := g.e.ℓ (g.U (event B.start B.lo)) - label (event B.start B.lo)
    ∃ φ : Divergence.Scalar,
      (PressureRows.Chart.mk u.sol φ g.e).Patch c₀ p ∧
      forward u.sol g.e.ℓ c₀ p = event b z ∧ ContDiffAt ℝ ∞ φ (event b z) := by
  exact (endpoint_pressure_patch_with_input hU hSpec he heq hB hb hj hPhys hTube hFloor hz x
    hLimit hp hSmooth).2

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.endpoint_pressure_level
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.endpoint_pressure_patch
