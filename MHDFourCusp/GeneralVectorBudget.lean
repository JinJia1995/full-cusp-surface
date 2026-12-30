import MHDFourCusp.GeneralVectorPeriod

/-!
# Localizing actual cut traces and restoring the magnetic reference
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.Centered
open Cusp FullShear FullBoundary Set Filter Topology
open Divergence (Point)
open scoped ContDiff
variable {U : State} {W : Set State} {ρ : ℝ} {datum : Cauchy.Datum}
    {u : Development (Cauchy.problem W datum)}
open Cusp.Chain
open General.Slab (enlarge)
private abbrev xyz (j : Fin 3) : Space := Pi.single j 1

theorem sub_constant_words {f : Datum} {x : Space} {C : ℝ} (U : State)
    (hf : ContDiffAt ℝ ∞ f x)
    (h : ∀ β : List (Fin 3), β.length ≤ 6 → ‖mixed xyz β f x‖ ≤ C)
    (α : List (Fin 3)) (ha : α.length ≤ 6) :
    ‖mixed xyz α (fun y => f y - U) x‖ ≤ C+‖U‖ := by
  change ‖mixed xyz α (f + fun _ => -U) x‖ ≤ _
  rw [Reg.mixed_add_local xyz α hf contDiffAt_const]
  have hc : ‖mixed xyz α (fun _ : Space => -U) x‖ ≤ ‖U‖ := by
    cases α with
    | nil => change ‖-U‖ ≤ ‖U‖; simp
    | cons j β =>
      rw [mixed_cons]
      have hz : Chain.directional xyz j (fun _ : Space => -U) = 0 := by
        funext y
        simp [Chain.directional]
      rw [hz,Reg.mixed_zero]
      simp
  exact (norm_add_le _ _).trans (add_le_add (h α ha) hc)

theorem Room.budget (room : Room U W ρ) {I : Type} (u : Development (Cauchy.problem W datum))
    (c a b H C d : ℝ) (ha : 0 < a) (hab : a < b) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (R T : I → Space → ℝ) (geom : LocalCutShape R T c a d)
    (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
      ‖mixed xyz α (R i) x‖ ≤ H)
    (hCell : ∀ i (X : ℝ) (y : FullAtlas.Y 2), |X-c| ≤ b →
      (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
      let x := normalPoint X y
      graphEvent (R i) x ∈ u.dom ∧ u.sol (graphEvent (R i) x) ∈ Metric.closedBall U ρ ∧
      CutTraceBound u.sol (R i) C x) :
    ∃ E ≥ (0:ℝ), ∃ g : I → Datum, ∀ i, Trace U u ρ E d (R i) (T i) (g i) := by
  let raw := fun i : I => cutTrace u.sol (R i)
  let f := fun i : I => fun x => raw i x - U + rest
  have hw (i : I) (x : Space) (hx : |x 0-c| ≤ b) :=
    lift_bounds room u (geom.cutSmooth i).continuous (geom.cutPeriodic i) (geom.cutPositive i)
      x (C := C) (fun y hy => hCell i (x 0) y hx hy)
  have hf (i : I) (x : Space) (hx : |x 0-c| ≤ b) : ContDiffAt ℝ ∞ (f i) x :=
    ((hw i x hx).2.2.1.sub contDiffAt_const).add contDiffAt_const
  have hper (i : I) (j : Fin 2) (x : Space) (hx : |x 0-c| ≤ b) :
      f i (x+(2*Real.pi) • xyz j.succ) = f i x :=
    congrArg (fun v => v - U + rest)
      (graphEvent_nhds_shift (enlarge room.ambient u) (geom.cutSmooth i).continuous
        (geom.cutPeriodic i) x (hw i x hx).1 (geom.cutPositive i x) j).self_of_nhds
  have flat (i : I) (x : Space) (hx : a < |x 0-c|) : grad (R i) x = 0 := by
    obtain ⟨a₀,h⟩ := geom.flatCut i
    funext j
    unfold grad
    rw [(h x hx).fderiv_eq,fderiv_const]
    rfl
  let P := C+‖U‖
  let A := ‖((Aug.coords (E := State) (W := SlopeState)).symm.toContinuousLinearMap)‖ *
    max P (‖embedSlope‖*H)
  have hP : 0 ≤ P := add_nonneg hC (norm_nonneg _)
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) (hP.trans (le_max_left _ _))
  have hs (i : I) (x : Space) (hx : |x 0-c| ≤ b) :
      ContDiffAt ℝ ∞ (fun y => profile (R i) (f i) y - (Aug.pair rest 0 : Aux)) x :=
    ((Aug.coords (E := State) (W := SlopeState)).symm.contDiff.contDiffAt.comp x
      ((hf i x hx).prodMk (embedSlope.contDiff.contDiffAt.comp x
        (grad_smooth (geom.cutSmooth i)).contDiffAt))).sub contDiffAt_const
  have hraw (i : I) (x : Space) (hx : |x 0-c| ≤ b) (α : List (Fin 3)) (hα : α.length ≤ 6) :
      ‖mixed xyz α (fun y => f i y-rest) x‖ ≤ P := by
    simp only [f,add_sub_cancel_right]
    exact sub_constant_words U (hw i x hx).2.2.1 (hw i x hx).2.2.2 α hα
  have val (i : I) (x : Space) (hx : |x 0-c| ≤ b) : f i x ∈ Metric.closedBall rest ρ := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    simp only [f,add_sub_cancel_right,← dist_eq_norm]
    exact (hw i x hx).2.1
  obtain ⟨E,hE,g,hDat⟩ := uniform_localized_trace_budget c a b ρ A ha hab room.positive.le hA R f
    geom.cutSmooth flat geom.cutSlope hs (fun i x hx α hα =>
      augmented_trace_word_le (geom.cutSmooth i).contDiffAt (hf i x hx) P H
        hP hH (hraw i x hx) (fun β h₀ hb => heightWords i x β h₀ (hb.trans (by decide))) α hα)
    val hper
  refine ⟨E,hE,fun i => move U (g i),?_⟩
  intro i
  obtain ⟨hgs,hgp,hTrace,hBound⟩ := hDat i
  refine ⟨geom.cutSmooth i,geom.roofSmooth i,geom.cutPeriodic i,geom.roofPeriodic i,
    move_smooth U hgs,move_periods U hgp,move_bound U (geom.cutSmooth i) hgs hBound,
    geom.cutPositive i,geom.cutSlope i,geom.roofSlope i,geom.roofGap i,?_,?_⟩
  · obtain ⟨a₀,flat⟩ := geom.flatCut i
    apply localized_cut_edge (enlarge room.ambient u) (geom.cutPositive i) flat
    intro x hx _
    have good := room.zone (Metric.ball_subset_closedBall
      (room.nested (hw i x (hx.trans hab.le)).2.1))
    exact ⟨good.1,good.2.1⟩
  intro x hx
  have core := geom.raisedSupport i x hx
  refine ⟨(hw i x (core.trans hab.le)).1,?_⟩
  change raw i x = g i x + (U-rest)
  rw [hTrace x core]
  change raw i x = raw i x - U + rest + (U - rest)
  abel

end MHDFourCusp.MHD.GraphVector.Centered
end
#print axioms MHDFourCusp.MHD.GraphVector.Centered.sub_constant_words
#print axioms MHDFourCusp.MHD.GraphVector.Centered.Room.budget
