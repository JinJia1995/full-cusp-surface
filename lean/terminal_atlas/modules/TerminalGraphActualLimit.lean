import TerminalGraphClosure
import TerminalMovingGraph
import TerminalFullGradient
import JoinField

namespace Cusp.TerminalUpgrade

open Set Filter
open Cusp.StripNorm Cusp.SimpleWave Cusp.Frame Cusp.Chain Cusp.Strip Cusp.FromGraph Cusp.Normal
open scoped Topology

variable {D : Type*} {ι κ E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype κ] [DecidableEq κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}
  {aux : Cusp.Reg.Region e t (Axes.origin e t) ax.L E k N L}
  {μ : MeasureTheory.Measure (ℝ × Icc lo up)} {data V : D → E}
  {s T : ℝ} {U W : ℕ → D → E} {b : Symbols ι E}
  {S : Q ι E → Cusp.LocalEnergy.Form E} {K : Set (Q ι E)}
  {M H : ℝ}

theorem graph_regular_limit
    (test : UniformTest b S K M H) (compact : IsCompact K)
    (sol : ClassicalLimit ax aux μ data (fun i => Reg.full θ s (U i) (W i)) T V)
    (localJet : ∀ x, θ x ∈ Ioo 0 T → LocalJets (fun i => Reg.full θ s (U i) (W i)) x) :
    ∃ C > 0, ∀ {u : ℝ} (_hu : u ∈ Ioo s T) (_h0 : 0 ≤ s)
      (z : Icc lo up) {φ : ℕ → ℝ} {p : ℝ}
      (_hφ : Tendsto φ atTop (𝓝 p)) {q : ℕ → Q ι E} {Q₀ : Q ι E}
      (_hq : Tendsto q atTop (𝓝 Q₀)) {m : ℝ}
      (_id : ∀ᶠ i in atTop, let X := ax.labelLine u z (φ i)
        q i ∈ K ∧ q i = recover a y b (physicalJet e (W i) X) ∧
        m ≤ (q i).2.1.1 ∧ 0 < (q i).2.1.1 ∧
        (q i).2.1.1 = (b.ℓ (directional e a (W i) X))⁻¹),
      let X := ax.labelLine u z p
      Q₀ ∈ K ∧ Q₀.1 = V X ∧ m ≤ Q₀.2.1.1 ∧
      Q₀.2.1.1 * b.ℓ (directional e a V X) = 1 ∧
      Q₀.2.1.1 * ‖directional e a V X‖ ≤ C ∧
      ∀ j, Q₀.2.1.1 * ‖directional e (y j) V X‖ ≤ C := by
  obtain ⟨B,hB,boundL⟩ := test.recovered_gradient compact
  obtain ⟨D',_,boundT⟩ := recovered_transverse_gradient test compact
  refine ⟨max B D',hB.trans_le (le_max_left _ _),?_⟩
  intro u hu h0 z φ p hφ q Q₀ hq m hid X
  let Y := fun i => ax.labelLine u z (φ i)
  have hX : θ X ∈ Ioo 0 T := by
    rw [(ax.labelLine_coord u z p).1]
    exact ⟨h0.trans_lt hu.1,hu.2⟩
  have cont : Continuous (ax.labelLine u z) :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have move : Tendsto Y atTop (𝓝 X) := (cont.tendsto p).comp hφ
  have eTime (i : ℕ) : θ (Y i) = u := (ax.labelLine_coord u z (φ i)).1
  have germ (i : ℕ) : Reg.full θ s (U i) (W i) =ᶠ[𝓝 (Y i)] W i := by
    have late : s < θ (Y i) := by rw [eTime]; exact hu.1
    filter_upwards [(θ.continuous.tendsto _).eventually (lt_mem_nhds late)] with w hw
    exact if_neg (not_le.mpr hw)
  have jet (j : κ) : Tendsto (fun i => directional e j (W i) (Y i)) atTop
      (𝓝 (directional e j V X)) := by
    apply (sol.jets X hX Y move (e j)).congr'
    exact Eventually.of_forall fun i =>
      congrArg (fun f : D →L[ℝ] E => f (e j)) (germ i).fderiv_eq
  have val : Tendsto (fun i => W i (Y i)) atTop (𝓝 (V X)) := by
    have moveVal := moving_values_of_localJets (localJet X hX) move
    have fixed := moving_values_of_localJets (localJet X hX)
      (tendsto_const_nhds (x := X))
    rw [← tendsto_nhds_unique fixed (sol.values X ⟨hX.1.le,hX.2⟩)]
    exact moveVal.congr' (Eventually.of_forall fun i => (germ i).eq_of_nhds)
  have hJ : Tendsto (fun i => (q i).2.1.1) atTop (𝓝 Q₀.2.1.1) :=
    (continuous_snd.fst.fst.tendsto Q₀).comp hq
  have Jstate : Tendsto (fun i => (q i).1) atTop (𝓝 (V X)) :=
    val.congr' (hid.mono fun i hi => (congrArg Prod.fst hi.2.1).symm)
  have prod := hJ.mul ((b.ℓ.continuous.tendsto _).comp (jet a))
  have proofProd : ∀ᶠ i in atTop,
      (q i).2.1.1 * b.ℓ (directional e a (W i) (Y i)) = 1 := by
    filter_upwards [hid] with i hi
    rw [hi.2.2.2.2]
    exact inv_mul_cancel₀ (inv_pos.mp (hi.2.2.2.1.trans_eq hi.2.2.2.2)).ne'
  refine ⟨compact.isClosed.mem_of_tendsto hq (hid.mono fun _ hi => hi.1),
    tendsto_nhds_unique ((continuous_fst.tendsto Q₀).comp hq) Jstate,
    ge_of_tendsto hJ (hid.mono fun _ hi => hi.2.2.1),
    tendsto_nhds_unique prod (tendsto_const_nhds.congr' (proofProd.mono fun _ h => h.symm)),?_,?_⟩
  · apply le_of_tendsto (hJ.mul (jet a).norm)
    filter_upwards [hid] with i hi
    have mem : recover a y b (physicalJet e (W i) (Y i)) ∈ K := hi.2.1 ▸ hi.1
    have pos : 0 < b.ℓ ((physicalJet e (W i) (Y i)).2 a) :=
      inv_pos.mp (hi.2.2.2.1.trans_eq hi.2.2.2.2)
    rw [hi.2.2.2.2]
    exact (boundL a y _ mem pos).trans (le_max_left _ _)
  · intro j
    apply le_of_tendsto (hJ.mul (jet (y j)).norm)
    filter_upwards [hid] with i hi
    have mem : recover a y b (physicalJet e (W i) (Y i)) ∈ K := hi.2.1 ▸ hi.1
    have pos : 0 < b.ℓ ((physicalJet e (W i) (Y i)).2 a) :=
      inv_pos.mp (hi.2.2.2.1.trans_eq hi.2.2.2.2)
    rw [hi.2.2.2.2]
    exact (boundT a y _ mem pos j).trans (le_max_right _ _)

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.graph_regular_limit
