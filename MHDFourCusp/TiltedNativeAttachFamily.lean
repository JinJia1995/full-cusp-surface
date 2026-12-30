import MHDFourCusp.TiltedVectorAttach
import MHDFourCusp.TiltedVectorRestart
import MHDFourCusp.TiltedRoofShrink

/-! A family of finite-energy graph traces can be restarted with a
common radius and attached to the same original development. The
trace graphs are fixed first; only the raised roofs are shortened
after the uniform native lifespan is available. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.FullBoundary FullShear Set Filter
open Divergence (Point)
open scoped ContDiff Topology

structure AttachDatum (datum : Cauchy.Datum) (u : Development (Cauchy.problem Ω datum))
    (K : Set State) (E d : ℝ) (R T : Space → ℝ) (g : Datum) : Prop where
  smoothCut : ContDiff ℝ ∞ R
  smoothRoof : ContDiff ℝ ∞ T
  cutPeriods : HeightPeriods R
  roofPeriods : HeightPeriods T
  dataSmooth : ContDiff ℝ ∞ g
  dataPeriods : Periods g
  energy : Bound K E R g
  positiveCut : ∀ x, 0 < R x
  cutSlope : ∀ x, slopeSize (grad R x) ≤ 9/16
  roofSlope : ∀ x, slopeSize (grad T x) ≤ 9/16
  roofGap : ∀ x, 0 ≤ T x-R x ∧ T x-R x ≤ d
  edge : TiltedSeam.OldEdge (Cauchy.problem Ω datum).B u.sol u.dom
    (R ∘ Cartesian.spaceProj 2) (7/4)
  trace : ∀ x, R x < T x → event (R x) x ∈ u.dom ∧ u.sol (event (R x) x) = g x

/-- This radius is chosen before the data, and is strict enough for
the old edge condition as well as the new characteristic cones. -/
def StrictTraceBall (ρ : ℝ) : Prop :=
  ∀ w ∈ Metric.closedBall rest ρ, w ∈ oblique ∧
    ∀ j : Fin 3, |w (v j)| + ConeSpeed.speed w < 7/4

/-- Convert a genuine covered physical trace and its localized datum
to the hypotheses of the finite-energy restart attachment. -/
theorem covered_attach_datum {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum))
    {R T : Space → ℝ} {g : Datum} {c a b ρ E d : ℝ} (hab : a ≤ b)
    (hSafe : StrictTraceBall ρ)
    (hR : ContDiff ℝ ∞ R) (hT : ContDiff ℝ ∞ T)
    (hRp : HeightPeriods R) (hTp : HeightPeriods T)
    (hg : ContDiff ℝ ∞ g) (hgp : Periods g)
    (hBudget : Bound (Metric.closedBall rest ρ) E R g)
    (hPos : ∀ x, 0 < R x)
    (hSr : ∀ x, slopeSize (grad R x) ≤ 9/16)
    (hSt : ∀ x, slopeSize (grad T x) ≤ 9/16)
    (hgap : ∀ x, 0 ≤ T x-R x ∧ T x-R x ≤ d)
    (hflat : ∃ a₀ : ℝ, ∀ x, a < |x 0-c| → R =ᶠ[𝓝 x] fun _ => a₀)
    (hsupport : ∀ x, R x < T x → |x 0-c| ≤ a)
    (hCover : ∀ x, |x 0-c| ≤ b → event (R x) x ∈ u.dom)
    (hVal : ∀ x, |x 0-c| ≤ b → u.sol (event (R x) x) ∈ Metric.closedBall rest ρ)
    (hTrace : ∀ x, |x 0-c| ≤ a → g x = u.sol (event (R x) x)) :
    AttachDatum datum u (Metric.closedBall rest ρ) E d R T g := by
  obtain ⟨a₀,hflat⟩ := hflat
  refine ⟨hR,hT,hRp,hTp,hg,hgp,hBudget,hPos,hSr,hSt,hgap,?_,?_⟩
  · exact localized_cut_edge u hPos hflat (fun x hx _ => hSafe _ (hVal x (hx.trans hab)))
  · intro x hx
    exact ⟨hCover x ((hsupport x hx).trans hab),(hTrace x (hsupport x hx)).symm⟩

theorem uniform_native_attach_family :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧ ∀ {I : Type} {datum : Cauchy.Datum}
      (u : Development (Cauchy.problem Ω datum)) (hu : Greatest u)
      (E d : ℝ) (hE : 0 ≤ E) (hd : 0 < d)
      (R T : I → Space → ℝ) (g : I → Datum),
      (∀ i, AttachDatum datum u (Metric.closedBall rest ρ) E d (R i) (T i) (g i)) →
      ∃ r > 0, ∃ J : Set Aux, IsCompact J ∧ J ⊆ domain ∧
      ∃ B ≥ (0:ℝ), ∃ θ > 0, θ ≤ 1 ∧ θ*d < r ∧
      ∀ i, ∃ F, Step J r B (R i) (g i) F ∧
        ∀ q : Point,
          let x := Cartesian.spaceProj 2 q
          let H := TiltedCutoff.shrinkRoof θ (R i) (T i)
          R i x < clock q → clock q < H x →
          q ∈ u.dom ∧ u.sol =ᶠ[𝓝 q] decode (R i) F := by
  obtain ⟨ρ,hρ,hΩ,hSp⟩ := ConeSpeed.closed_ball_speed ConeSpeed.speed_margin
  let K := Metric.closedBall rest (ρ/2)
  let G := Metric.ball rest ρ
  have hGΩ : G ⊆ oblique := Metric.ball_subset_closedBall.trans hΩ
  have hKG : K ⊆ G := by
    intro w hw
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hρ))
  have hSv : Safe G := by
    intro w hw
    have ho := (hGΩ hw).1
    exact ⟨ho,fun j x => (ConeSpeed.symbol_bound j ho x).trans
      (mul_le_mul_of_nonneg_right (hSp w (Metric.ball_subset_closedBall hw) j).le
        (ConeSpeed.metric_nonneg ho x))⟩
  have hSK : Safe K := fun w hw => hSv w (hKG hw)
  refine ⟨ρ/2,half_pos hρ,?_,?_⟩
  · intro w hw
    have hw' : w ∈ Metric.closedBall rest ρ := Metric.ball_subset_closedBall (hKG hw)
    exact ⟨hΩ hw',hSp w hw'⟩
  intro I datum u hu E d hE hd R T g hDat
  let P := Cauchy.problem Ω datum
  have hsb : SpeedBound P metric G (7/4) := by
    intro j w hw q
    rw [ConeSpeed.fluxForm_eq]
    exact (hSv w hw).2 j q
  have speedG (w : State) (hw : w ∈ G) (v : Point) (hv : v ∈ P.B w) : ‖v‖ ≤ 7/4 :=
    contains_propagation (Q := P) (symmetric_on domain_open (Subset.refl Ω))
      (fun _ hx => (hGΩ hx).1) (by norm_num : (1:ℝ) ≤ 7/4) hsb w hw hv
  obtain ⟨r,hr,J,hJ,hJG,B,hB,solve⟩ := native Metric.isOpen_ball (isCompact_closedBall rest (ρ/2))
    hSK hKG hE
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
  exact attach_actual u hu (step_solution step hJd a.smoothCut a.cutPeriods)
    (fun w hw => hSv w (hJP hw)) (fun w hw v hv => speedG w (hJP hw) v hv)
    a.smoothCut hH a.cutPeriods hHp a.positiveCut a.cutSlope (fun x => (hGap x).2)
    hHs a.edge (fun x hx => a.trace x ((hSupport x).mp hx)) q hlo hhi

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_native_attach_family

