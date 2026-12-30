import MHDFourCusp.LowerMatrixTrace
import MHDFourCusp.PressureTracePrefix

/-!
# Keeping a matching extension in the entrance range

The incoming label and state have distance O(ε) from their rest
values. The residual is O(ε³). The time modulus changes each of
these quantities by at most ε⁵. The spacing is already in (0,1]
by control of the regular prefix. These estimates keep the full
packed state in the original compact set.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureEnergy (Box event)
open MHD.PressureWord hiding rest
open ClockVariation

variable {B b : Box} {f g : PressureRows.Chart} {c Y H : ℝ}

/-- Transfer each low derivative directly from the original face,
including derivatives in the time direction. -/
theorem MatchesFace.trace_drift (hm : MatchesFace B f b g)
    (hc : TerminalTrace.Controlled b g c Y) (hl : b.stop-b.start ≤ H)
    {β : PressureWord.Word} (hβ : β.length ≤ 13) {s : ℝ} (hs : s ∈ Icc b.start b.stop)
    {z : PressureEnergy.Space} (hz : z ∈ Icc b.lo b.hi) :
    dist (jet β (state g) (event s z)) (jet β (state f) (event B.start z)) ≤
      TerminalTrace.radius c Y H := by
  obtain ⟨cut,u,r,R,D,A,M,C,n,tube,hn,emb,hC,ha,h₀,hy⟩ := hc
  have hh := TerminalTrace.holder emb hC tube hn
    (fun t ht => ha t (Icc_subset_Icc_right hs.2 ht))
    (fun t ht => h₀ t (Icc_subset_Icc_right hs.2 ht))
    hs (left_mem_Icc.mpr hs.1) hβ hz
  have hc₀ := tube.rate
  have hY := (Sobolev.factor_nonneg _ hC A M).trans hy
  have ht := (sub_le_sub_right hs.2 b.start).trans hl
  rw [dist_eq_norm,← (jet_congr (hm.state_germ z (hm.cell ▸ hz)) β).eq_of_nhds,← hm.time]
  exact hh.trans (mul_le_mul
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le_two) hc₀.le)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht (by positivity)))
    (Real.sqrt_nonneg _) (by positivity))

variable {ε ρ L κ M K R : ℝ} {i : Family}

structure RangeSmall (i : Family) (ε ρ L κ M : ℝ) : Prop where
  close : firstCost i L ρ M * ε + ε^5 ≤ κ
  residual : (L + residualCost i ρ M) * ε^3 + ε^5 ≤ 1

theorem range_small (i : Family) (ρ L M : ℝ) (hκ : 0 < κ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), RangeSmall i ε ρ L κ M := by
  have hf : ContinuousAt (fun ε : ℝ => firstCost i L ρ M * ε + ε^5) 0 := by fun_prop
  have hg : ContinuousAt (fun ε : ℝ => (L + residualCost i ρ M) * ε^3 + ε^5) 0 := by fun_prop
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [hf.eventually_lt (continuousAt_const (y := κ)) (by simpa using hκ),
    hg.eventually_lt (continuousAt_const (y := (1:ℝ))) (by simp)] with ε hf' hg'
  exact ⟨hf'.le,hg'.le⟩

private theorem RangeSmall.mem (h : RangeSmall i ε ρ L κ M) {v w : Q}
    (hd : dist v w ≤ ε^5) (ha : dist (w.1,w.2.1.2) (rest,0) ≤ firstCost i L ρ M * ε)
    (hw : ‖w.2.2‖ ≤ (L + residualCost i ρ M) * ε^3)
    (hj : 0 < v.2.1.1) (hu : v.2.1.1 ≤ 1) :
    v ∈ rangeSet κ (stateBound i ρ L κ M) := by
  simp only [Prod.dist_eq,max_le_iff] at hd
  have hv : dist (v.1,v.2.1.2) (w.1,w.2.1.2) ≤ ε^5 := by
    rw [Prod.dist_eq]
    exact max_le hd.1 hd.2.1.2
  have h₀ : dist (v.1,v.2.1.2) (rest,0) ≤ κ :=
    (dist_triangle _ (w.1,w.2.1.2) _).trans
      ((add_le_add hv ha).trans ((add_comm _ _).le.trans h.close))
  have h₁ : ‖v.2.2‖ ≤ 1 := by
    have hr := norm_sub_norm_le v.2.2 w.2.2
    rw [← dist_eq_norm] at hr
    have hd' : dist v.2.2 w.2.2 ≤ ε^5 := by
      rw [Prod.dist_eq]
      exact max_le hd.2.2.1 hd.2.2.2
    linarith only [hr,hd',hw,h.residual]
  refine ⟨Metric.mem_closedBall.mpr ?_,h₀⟩
  rw [Prod.dist_eq,max_le_iff,dist_zero_right] at h₀
  have h₂ : ‖v.1‖ ≤ ‖rest‖ + κ := by
    linarith only [h₀.1,norm_sub_norm_le v.1 rest,dist_eq_norm v.1 rest]
  have h₃ := h₀.2.trans (le_add_of_nonneg_left (norm_nonneg rest))
  have h₄ : 1 ≤ stateBound i ρ L κ M := (le_max_left _ _).trans (le_max_right _ _)
  rw [dist_zero_right,Prod.norm_def,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hj]
  exact max_le (h₂.trans (le_max_left _ _)) (max_le
    (max_le (hu.trans h₄) (h₃.trans (le_max_left _ _))) (h₁.trans h₄))

variable {q : ℕ} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i}

/-- The original radius works on the entire prefix. Only the time
modulus, the spacing bounds and the incoming estimates are used. -/
theorem Cell.range_extension (h : Cell q ρ L κ M K B u w) (hq : 54 ≤ q)
    (hs : RangeSmall i ε ρ L κ M) (hm : MatchesFace B (chart u w ρ) b g)
    (hc : TerminalTrace.Controlled b g c Y) (hl : b.stop-b.start ≤ H)
    (hr : TerminalTrace.radius c Y H ≤ ε^5) :
    b.On (fun z => state g z ∈ rangeSet κ (stateBound i ρ L κ M)) := by
  intro s ht z hz
  have hd := (hm.trace_drift hc hl (β := []) (by decide) ht hz).trans hr
  have hp := h.points _ (left_mem_Icc.mpr B.time) z (hm.cell ▸ hz)
  obtain ⟨_,_,_,_,_,_,_,_,_,tube,_⟩ := hc
  exact hs.mem hd hp.first (hp.residual hq) (tube.smooth s ht z hz).valid.positive
    (tube.upper s ht z hz)

end MHDFourCusp.Terminal.EntranceCell
end
