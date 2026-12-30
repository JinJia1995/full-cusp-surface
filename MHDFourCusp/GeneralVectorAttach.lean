import MHDFourCusp.TiltedVectorAttach
import MHDFourCusp.GeneralSlabMaximal

/-!
# Attaching a spacelike graph inside the prescribed state domain
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.Centered
open Cusp Cusp.FullBoundary Set Filter
open Divergence (Point Field dt dx spatial SolvesAt)
open scoped Topology ContDiff

variable {W : Set State} {datum : Cauchy.Datum}
local notation "P" => Cauchy.problem W datum

private theorem physical_equation {U : Field} {p₀ : Point} :
    SolvesAt U p₀ ↔ U p₀ ∈ Ω ∧ Cartesian.equation (P).A (P).D U p₀ := by
  change (U p₀ ∈ Ω ∧ residual (U p₀) (fderiv ℝ U p₀ dt) (spatial U p₀) = 0) ↔ _
  rw [residual_split]
  rfl

private theorem project_vertical (p₀ : Point) (t : ℝ) :
    Cartesian.spaceProj 2 (vertical p₀ t) = Cartesian.spaceProj 2 p₀ := by
  funext j
  cases j using Fin.cases with
  | zero => exact FullAtlas.long_event _ _ _
  | succ j => exact congrFun (FullAtlas.transverse_event _ _ _) j

private theorem graph_shift (p₀ : Point) (i : Fin 2) :
    Cartesian.spaceProj 2 (p₀+(P).period i • Cartesian.e (some i.succ)) =
      Cartesian.spaceProj 2 p₀ + (2*Real.pi) • (Pi.single i.succ 1 : Space) := by
  rw [map_add,map_smul,← Cartesian.spatial_single,Cartesian.spaceProj_spatial]
  rfl

theorem attach_actual (u : Development P) (hu : Greatest u) (press : W ⊆ Ω)
    {K : Set State} {R T : Space → ℝ} {g : Datum} {r : ℝ} {V : Field}
    (sol : Solution K r R g V)
    (hSafe : Safe K) (sub : K ⊆ W)
    (speed : ∀ z ∈ K, ∀ w ∈ (P).B z, ‖w‖ ≤ 7/4)
    (hR : ContDiff ℝ ∞ R) (hT : ContDiff ℝ ∞ T)
    (hRp : HeightPeriods R) (hTp : HeightPeriods T)
    (hpositive : ∀ x, 0 < R x) (hSlope : ∀ x, slopeSize (grad R x) ≤ 9/16)
    (hBand : ∀ x, T x-R x < r)
    (hSlopeT : ∀ x, slopeSize (grad T x) ≤ 9/16)
    (hEdge : TiltedSeam.OldEdge (P).B u.sol u.dom (R ∘ Cartesian.spaceProj 2) (7/4))
    (hReal : ∀ x, R x < T x → event (R x) x ∈ u.dom ∧ u.sol (event (R x) x) = g x)
    (q : Point) (hlo : R (Cartesian.spaceProj 2 q) < clock q)
    (hhi : clock q < T (Cartesian.spaceProj 2 q)) :
    q ∈ u.dom ∧ u.sol =ᶠ[𝓝 q] V := by
  let X := Cartesian.spaceProj 2
  let G := R ∘ X
  let H := T ∘ X
  have hrng (p : Point) (hl : G p ≤ clock p) (ht : clock p < H p) :
      |clock p - R (X p)| < r := by
    change |clock p - G p| < r
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (sub_lt_sub_right ht _).trans (hBand (X p))
  have gcoord (p : Point) (hp : clock p = G p) : event (R (X p)) (X p) = p := by
    change event (G p) (X p) = p
    rw [← hp]
    exact event_of_point p
  have real (p : Point) (ep : clock p = G p) (hp : clock p < H p) :
      p ∈ u.dom ∧ u.sol p = g (X p) := by
    have ht : R (X p) < T (X p) := by
      change G p < H p
      rw [← ep]
      exact hp
    simpa only [gcoord p ep] using hReal (X p) ht
  have Rp (i : Fin 2) (p : Point) : G (p+(P).period i • Cartesian.e (some i.succ)) = G p := by
    simpa only [G,X,Function.comp_apply,graph_shift (W := W) (datum := datum)] using hRp i (X p)
  have Tp (i : Fin 2) (p : Point) : H (p+(P).period i • Cartesian.e (some i.succ)) = H p := by
    simpa only [H,X,Function.comp_apply,graph_shift (W := W) (datum := datum)] using hTp i (X p)
  have jet (p : Point) (ep : clock p = G p) (hp : clock p < H p) :
      u.sol p = V p ∧ fderiv ℝ u.sol p = fderiv ℝ V p := by
    have xok : R (X p) < T (X p) := by
      change G p < H p
      rw [← ep]
      exact hp
    have rp := real p ep hp
    have sv := sol.equation p (hrng p ep.ge hp)
    have ht : 0 < clock p := (hpositive (X p)).trans_le ep.ge
    have su : SolvesAt u.sol p :=
      (physical_equation (W := W) (datum := datum)).mpr ⟨press (u.safe rp.1),u.solves p rp.1 ht⟩
    have hk : u.sol p ∈ K := by
      rw [rp.2,← sol.trace (X p),gcoord p ep]
      exact sol.values p (hrng p ep.ge hp).le
    have heq : (fun x => u.sol (event (R x) x)) =ᶠ[𝓝 (X p)]
        (fun x => V (event (R x) x)) := by
      filter_upwards [(isOpen_lt hR.continuous hT.continuous).mem_nhds xok] with x hx
      exact (hReal x hx).2.trans (sol.trace x).symm
    have du := ((u.smooth p rp.1).contDiffAt (world_nhds ht)).differentiableAt (by simp)
    have dv := sol.smooth.differentiable (by simp) p
    refine ⟨by rw [rp.2,← sol.trace (X p),gcoord p ep],?_⟩
    have J := seam_jet (R := R) (x := X p) hR
      ((gcoord p ep).symm ▸ du) ((gcoord p ep).symm ▸ dv)
      ((gcoord p ep).symm ▸ su) ((gcoord p ep).symm ▸ sv)
      hSafe ((gcoord p ep).symm ▸ hk) (hSlope (X p)) heq
    simpa only [gcoord p ep] using J
  have hRestart : TiltedSeam.Restart (R := G) (T := H) (V := V) u := by
    refine ⟨hR.continuous.comp X.continuous,hT.continuous.comp X.continuous,fun p => hpositive (X p),
      ?_,?_,Rp,Tp,fun p eq hp => (real p eq hp).1,jet,sol.smooth.of_le (by simp),?_,?_,?_⟩
    · intro p t
      exact congrArg R (project_vertical p t)
    · intro p t
      exact congrArg T (project_vertical p t)
    · exact fun p hl ht => sub (sol.values p (hrng p hl ht).le)
    · exact fun p hl ht => ((physical_equation (W := W) (datum := datum)).mp
        (sol.equation p (hrng p hl ht))).2
    · intro i p _ _
      exact sol.periods i p
  have hLipschitzR := height_slope (by norm_num : (0:ℝ) ≤ 9/16)
    (hR.differentiable (by simp)) hSlope
  have hLipschitzT := height_slope (by norm_num : (0:ℝ) ≤ 9/16)
    (hT.differentiable (by simp)) hSlopeT
  exact TiltedSeam.greatest_attach u hRestart hu
    (by norm_num : (0:ℝ) < 7/4) (by norm_num : (0:ℝ) ≤ 9/16)
    (by norm_num) hLipschitzR hLipschitzT hEdge
    (fun p hl hhi => speed _ (sol.values p (hrng p hl hhi).le)) q hlo hhi

end MHDFourCusp.MHD.GraphVector.Centered
end
#print axioms MHDFourCusp.MHD.GraphVector.Centered.attach_actual
