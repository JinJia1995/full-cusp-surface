import MHDFourCusp.GeneralVectorRoom

/-!
# A single lifespan for a family of old pressure sections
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

theorem Room.attach (room : Room U W ρ) {I : Type} (hu : Greatest u)
    (E d : ℝ) (hE : 0 ≤ E) (hd : 0 < d)
    (R T : I → Space → ℝ) (g : I → Datum)
    (hDat : ∀ i, Trace U u ρ E d (R i) (T i) (g i)) :
    ∃ r > 0, ∃ J : Set Aux, IsCompact J ∧ J ⊆ domain ∧
      ∃ B ≥ (0:ℝ), ∃ θ > 0, θ ≤ 1 ∧ θ*d < r ∧
      ∀ i, ∃ F, Step U J r B (R i) (g i) F ∧
        ∀ q : Point,
          let x := Cartesian.spaceProj 2 q
          let H := TiltedCutoff.shrinkRoof θ (R i) (T i)
          R i x < clock q → clock q < H x →
          q ∈ u.dom ∧ u.sol =ᶠ[𝓝 q] decode (R i) F := by
  let G := Metric.ball U (2*ρ)
  obtain ⟨r,hr,J,hJ,hJG,B,hB,solve⟩ := native U Metric.isOpen_ball (isCompact_closedBall U ρ)
    (fun w hw => room.safe w (room.nested hw)) room.nested hE
  have hJd : J ⊆ domain := hJG.trans inter_subset_left
  have hJP : Aug.physical '' J ⊆ G := by
    rintro _ ⟨w,hw,rfl⟩
    exact (hJG hw).2
  obtain ⟨θ,hθ,hθ₁,hθr,shorten⟩ := TiltedCutoff.shorten_after_restart d r (9/16) hd hr
  refine ⟨r,hr,J,hJ,hJd,B,hB,θ,hθ,hθ₁,hθr,?_⟩
  intro i
  let a := hDat i
  obtain ⟨F,step⟩ := solve (R i) (g i) a.smoothCut a.cutPeriods a.dataSmooth a.dataPeriods a.energy
  let H := TiltedCutoff.shrinkRoof θ (R i) (T i)
  obtain ⟨hH,hHs,hGap,hSupport,hHper⟩ :=
    shorten (R i) (T i) a.smoothCut a.smoothRoof
      (fun x => ⟨a.cutSlope x,a.roofSlope x⟩) a.roofGap
  have hHp : HeightPeriods H := fun j => hHper _ (a.cutPeriods j) (a.roofPeriods j)
  refine ⟨F,step,?_⟩
  intro q
  dsimp only
  intro hlo hhi
  exact attach_actual u hu room.ambient (step_solution step hJd a.smoothCut a.cutPeriods)
    (fun w hw => room.safe w (hJP hw)) (hJP.trans room.inside)
    (fun w hw v hv => room.speed datum w (hJP hw) v hv)
    a.smoothCut hH a.cutPeriods hHp a.positiveCut a.cutSlope (fun x => (hGap x).2)
    hHs a.edge (fun x hx => a.trace x ((hSupport x).mp hx)) q hlo hhi

end MHDFourCusp.MHD.GraphVector.Centered
end
#print axioms MHDFourCusp.MHD.GraphVector.Centered.Room.attach
