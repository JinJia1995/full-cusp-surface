import MHDFourCusp.TiltedBufferedLabelRestart

/-! A real old collar tent controls the closed time interval as
well. The initial endpoint uses vertical closure in the same
development and continuity of the old jets. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullBoundary Set Filter
open scoped ContDiff Topology

def normalizedOld (ε : ℝ) (u : Divergence.Field) (p : Divergence.Point) :=
  ε⁻¹ • (u p-rest)

theorem closed_old_normalized_tent {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum)) (ε a d x C : ℝ) (y : FullAtlas.Y 2)
    (ha : 0 < a) (hd : 0 < d) (N : ℕ)
    (hBaseSmooth : ContDiffAt ℝ ∞ u.sol (FullAtlas.event a x y))
    (hOpen : ∀ t ∈ Ioc a (a+d),
      let p := FullAtlas.event t x y
      p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧
        ∀ β : PressureWord.Word, β.length ≤ N →
          ‖PressureWord.jet β (normalizedOld ε u.sol) p‖ ≤ C) :
    ∀ t ∈ Icc a (a+d), let p := FullAtlas.event t x y
      p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧
        ∀ β : PressureWord.Word, β.length ≤ N →
          ‖PressureWord.jet β (normalizedOld ε u.sol) p‖ ≤ C := by
  intro t ht
  by_cases ht' : a < t
  · exact hOpen t ⟨ht',ht.2⟩
  have he : t = a := le_antisymm (le_of_not_gt ht') ht.1
  subst t
  let z := normalPoint x y
  have ht₁ : a+d ∈ Ioc a (a+d) := ⟨by linarith only [hd],le_rfl⟩
  have hreach := (hOpen (a+d) ht₁).1
  rw [← event_normalPoint] at hreach
  have hdom : event a z ∈ u.dom :=
    lowered_graph_inside u (R := fun _ => a) (S := fun _ => a+d) hreach ha.le (by dsimp; linarith only [hd])
  have hs : ContDiffAt ℝ ∞ u.sol (event a z) := by
    rw [event_normalPoint]
    exact hBaseSmooth
  rw [← event_normalPoint]
  refine ⟨hdom,hs,?_⟩
  intro β hβ
  have hnorm : ContDiffAt ℝ ∞ (normalizedOld ε u.sol) (event a z) :=
    (hs.sub contDiffAt_const).const_smul _
  have hc : ContinuousAt (fun t : ℝ => event t z) a :=
    (continuous_id.smul continuous_const).add continuous_const |>.continuousAt
  have hj : ContinuousAt
      (fun t : ℝ => PressureWord.jet β (normalizedOld ε u.sol) (event t z)) a :=
    ContinuousAt.comp (g := PressureWord.jet β (normalizedOld ε u.sol))
      (f := fun t : ℝ => event t z) (PressureWord.jet_smooth hnorm β).continuousAt hc
  have hh : Tendsto (fun t : ℝ => ‖PressureWord.jet β (normalizedOld ε u.sol) (event t z)‖)
      (𝓝[>] a) (𝓝 ‖PressureWord.jet β (normalizedOld ε u.sol) (event a z)‖) :=
    hj.norm.tendsto.mono_left nhdsWithin_le_nhds
  have hlim (t : ℝ) : t ∈ Ioc a (a+d) →
      ‖PressureWord.jet β (normalizedOld ε u.sol) (event t z)‖ ≤ C := by
    intro ht
    rw [event_normalPoint]
    exact (hOpen t ht).2.2 β hβ
  apply le_of_tendsto (f := fun t : ℝ => ‖PressureWord.jet β (normalizedOld ε u.sol) (event t z)‖) hh
  have htEv : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a (a+d) :=
    Ioo_mem_nhdsGT (show a < a+d by linarith only [hd])
  exact htEv.mono fun t ht => hlim t (Ioo_subset_Ioc_self ht)

/-- The smallness ball and the ordinary physical jet budget follow from
the normalized tent on the same old solution. No core spacing enters. -/
theorem physical_tent_from_normalized_old (u : Divergence.Field)
    (ε C ρ : ℝ) (he : 0 < ε) (he₁ : ε ≤ 1) (hC : 0 ≤ C) (hsmall : ε*C ≤ ρ)
    (p : Divergence.Point) (hs : ContDiffAt ℝ ∞ u p)
    (N : ℕ) (hJ : ∀ β : PressureWord.Word, β.length ≤ N →
          ‖PressureWord.jet β (normalizedOld ε u) p‖ ≤ C) :
    u p ∈ Metric.closedBall rest ρ ∧
    ∀ β : PressureWord.Word, β.length ≤ N →
      ‖PressureWord.jet β u p‖ ≤ C+‖rest‖ := by
  have hE : ∀ v, u v = ε • normalizedOld ε u v + rest := by
    intro v
    rw [normalizedOld,smul_inv_smul₀ he.ne',sub_add_cancel]
  let z := normalizedOld ε u
  have h0 : ‖z p‖ ≤ C := hJ [] (by simp)
  have hmul (β : PressureWord.Word) (hβ : β.length ≤ N) :
      ‖ε • PressureWord.jet β z p‖ ≤ ε*C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (hJ β hβ) he.le
  refine ⟨?_,?_⟩
  · rw [Metric.mem_closedBall,dist_eq_norm,hE p,add_sub_cancel_right]
    exact (hmul [] (by simp)).trans hsmall
  · intro β hβ
    have hz : ContDiffAt ℝ ∞ z p := (hs.sub contDiffAt_const).const_smul _
    have heq : u = (fun v => ε • z v) + fun _ => rest := funext hE
    rw [heq]
    change ‖PressureWord.jet β (fun v => ε • z v + rest) p‖ ≤ _
    rw [PressureWord.jet_add (hz.const_smul ε) (contDiffAt_const (c := rest))]
    have hj : PressureWord.jet β (fun v => ε • z v) p = ε • PressureWord.jet β z p := by
      exact PressureWord.jet_linear hz (ε • ContinuousLinearMap.id ℝ State) β
    rw [hj]
    have hrest : ‖PressureWord.jet β (fun _ : Divergence.Point => rest) p‖ ≤ ‖rest‖ := by
      cases β with
      | nil => rfl
      | cons j β =>
        rw [PressureWord.jet_cons]
        have hz' : PressureWord.step j (fun _ : Divergence.Point => rest) = 0 := by
          funext x
          simp [PressureWord.step,Chain.directional]
        rw [hz']
        change ‖PressureWord.jet β (fun _ : Divergence.Point => (0:State)) p‖ ≤ ‖rest‖
        rw [PressureWord.jet_zero]
        simp
    exact (norm_add_le _ _).trans (add_le_add ((hmul β hβ).trans
      (mul_le_of_le_one_left hC he₁)) hrest)

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.closed_old_normalized_tent
#print axioms MHDFourCusp.MHD.GraphVector.physical_tent_from_normalized_old
