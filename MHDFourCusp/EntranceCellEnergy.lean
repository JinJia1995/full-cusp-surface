import MHDFourCusp.EntranceCellLow
import MHDFourCusp.PressureNext
import MHDFourCusp.PressureEntryCost

/-!
# High and low energy inequalities on the incoming pressure cells

The cutoff for integration and the increasing function in the
multiplier have distinct roles. We take the latter to be the identity
and use the same positive compression constant in both estimates.

The derivative bound, the lower order coefficient bound and the
threshold on the commutation order can depend on the strip. The
estimates retain the source and boundary terms.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.PressureWord
open MHD.PressureEnergy.Solution (Bounds)
variable {E A η M H K c G : ℝ} {B : Box} {f : PressureRows.Chart}

theorem finite_slice (h : PressureWord.Strip B f id) (N : ℕ) :
    ∃ F > (0:ℝ), ∀ s ∈ Icc B.start B.stop, Hierarchy.sliceBound B f N F s := by
  classical
  have hh (α : PressureWord.Word) : ∃ F > (0:ℝ),
      B.On (fun z => ‖(PressureWord.jet α (state f) z,PressureWord.jet α f.Φ z)‖ ≤ F) :=
    bounded (f := fun z => (PressureWord.jet α (state f) z,PressureWord.jet α f.Φ z))
      fun s ht z hz => ((PressureWord.jet_smooth (h.smooth s ht z hz).packed α).prodMk
        (PressureWord.jet_smooth (h.smooth s ht z hz).graph α)).continuousAt
  choose F hF hb using hh
  obtain ⟨K,hK⟩ := ((Hierarchy.positive N).image F).exists_le
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s ht α hα z hz
  have he := (hb α s ht z hz).trans
    ((hK _ (Finset.mem_image_of_mem F hα)).trans (le_max_right 1 K))
  rwa [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at he

/-- The bounds for this specific chart include the signed space-time
remainder and the weighted square estimate. -/
structure Estimates (B : Box) (f : PressureRows.Chart) (δ c H E G T₀ : ℝ) (n : ℕ) : Prop where
  compare : ∀ s ∈ Icc B.start B.stop, Cusp.Equivalence.Compare T₀
    (Hierarchy.energy B f id (test δ) n s) (Hierarchy.direct B f n s)
  entrance : ∃ F > (0:ℝ), Hierarchy.sliceBound B f n F B.start ∧
    Hierarchy.energy B f id (test δ) n B.start ≤ T₀ * Hierarchy.input B n F B.start
  squares : Top.budget B f n c ≤
    Real.exp (5*(2+Top.multiplier n c)/c) * Top.initialCost B f n c H E
  integrated : Hierarchy.budget B f id (test δ) c c n ≤
    Hierarchy.signedCost B f id (test δ) G c H E n
  derivative : ∀ s ∈ Ico B.start B.stop, ∃ v,
    HasDerivWithinAt (Hierarchy.energy B f id (test δ) n) v (Ici s) s ∧
    v + Hierarchy.damping B f id (test δ) c c n s ≤
      Hierarchy.rate n c G * μ B f s ^ (-(9:ℝ)/10) * Hierarchy.energy B f id (test δ) n s +
        Hierarchy.remainder B f id (test δ) c H E n s

structure Energy (B : Box) (f : PressureRows.Chart) (δ κ c H E A G : ℝ) : Prop where
  top : Top.Tube B f id rest κ E A c
  low : Bounds B f id (test δ) δ c G
  range : B.On (fun z => state f z ∈ rangeSet κ E)
  region : NormalRows.Region (PressureWord.symbols f.e) (rangeSet κ E) (neighborhood κ)
  envelope : Top.Envelope f.e rest κ H
  control : ∃ C > (0:ℝ), Top.Controlled f.e rest κ E A C
  estimates : ∃ T₀ ≥ (1:ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, Estimates B f δ c H E G T₀ n

theorem energy (hr : Radius i κ H) (he : 0 < ε) (hf : f.e = branch i ε) (hA : 0 ≤ A)
    (h : Top.Tube B f id rest κ E A c) (a : Bounds B f id (test δ) δ c G) :
    Energy B f δ κ c H E A G := by
  obtain ⟨hK,_,Y,Z,hT⟩ := hr.region he E
  obtain ⟨C,hC,hc⟩ := hr.controlled he E hA
  have hg := hr.envelope ε
  rw [← hf] at hK hT hc hg
  have hm : B.On (fun z => state f z ∈ rangeSet κ E) :=
    fun s ht z hz => in_range (h.close s ht z hz) (h.bounded s ht z hz)
  obtain ⟨k,hk⟩ := Top.threshold C c
  obtain ⟨m,hm'⟩ := exists_nat_gt ((10:ℝ)/9 * (2 + 6/5 * Weights.s₀ 3))
  refine ⟨h,a,hm,hK,hg,⟨C,hC,hc⟩,Hierarchy.constant Y Z,Hierarchy.constant_one hT,max k m,?_⟩
  intro n hn
  have hl := hk n ((le_max_left _ _).trans hn)
  have hn' : (m:ℝ) ≤ n := by exact_mod_cast (le_max_right k m).trans hn
  have hp : 2 ≤ 9/10 * (n:ℝ) - 6/5 * Weights.s₀ 3 := by linarith only [hm',hn']
  obtain ⟨F,hF,hB⟩ := finite_slice h.toStrip n
  have hb := hB _ (left_mem_Icc.mpr B.time)
  exact ⟨fun _ hs => Hierarchy.compare h a hT hm n hs,
    ⟨F,hF,hb,Hierarchy.entrance_energy h a hT hm hp hb⟩,
    h.squares hc hC.le hg hr.bound hl hp,
    Hierarchy.signed h a hc hC.le hg hr.bound hl hp,
    fun _ hs => Hierarchy.reduced h a hc hC.le hg hr.bound hl hp hs⟩

namespace Cell
variable (h : Cell q ρ L κ M K B u w) (hr : LowRadius i κ H)
  (hd : 0 < δ) (hf : Fits ε (τ i) δ B)
include h hr hd hf

/-- At the original gain in the entrance theorem all three numerical
bounds are obtained on this cell. -/
theorem energy :
    ∃ E A G : ℝ, 0 < E ∧ 0 < A ∧ 0 < G ∧
      Energy B (chart u w ρ) δ κ (fraction i * ε) H E A G := by
  obtain ⟨E,A,hE,hA,ht⟩ := h.tube
  obtain ⟨G,hG,hl⟩ := h.low hr hd hf
  exact ⟨E,A,G,hE,hA,hG,EntranceCell.energy hr.toRadius h.clock.scale.pos rfl hA.le ht hl⟩

/-- With the larger gain the bound on (U,J,K,V,W) is independent of ε. -/
theorem fixed (hq : 54 ≤ q) :
    ∃ A G : ℝ, 0 < A ∧ 0 < G ∧ Energy B (chart u w ρ) δ κ (fraction i * ε) H
      (stateBound i ρ L κ M) A G := by
  obtain ⟨A,hA,ht⟩ := h.tube_fixed hq
  obtain ⟨G,hG,hl⟩ := h.low hr hd hf
  exact ⟨A,G,hA,hG,EntranceCell.energy hr.toRadius h.clock.scale.pos rfl hA.le ht hl⟩

end Cell

end MHDFourCusp.Terminal.EntranceCell
end
