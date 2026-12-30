import MHDFourCusp.TiltedVectorDatum
import MHDFourCusp.ConeSpeed
import MHDFourCusp.TiltedSeamJet
import MHDFourCusp.TiltedSeamDevelopment
import MHDFourCusp.TiltedNestedRoof

/-! Attach the all-direction graph restart to the original MHD
development. The artificial exterior trace is never treated as old data. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.FullBoundary Set Filter
open Divergence (Point Field dt dx spatial SolvesAt)
open scoped Topology ContDiff

theorem safe_ball : ∃ ρ : ℝ, 0 < ρ ∧ Safe (Metric.closedBall rest ρ) := by
  obtain ⟨ρ,hρ,hK,h⟩ := ConeSpeed.closed_ball_speed ConeSpeed.speed_margin
  refine ⟨ρ,hρ,fun u hu => ⟨(hK hu).1,?_⟩⟩
  intro j x
  have hp := (hK hu).1
  exact (ConeSpeed.symbol_bound j hp x).trans
    (mul_le_mul_of_nonneg_right (h u hu j).le (ConeSpeed.metric_nonneg hp x))

variable {datum : Cauchy.Datum}
local notation "P" => Cauchy.problem Ω datum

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
  rw [map_add,map_smul,← Cartesian.spatial_single,Cartesian.spaceProj_spatial] <;> rfl

/-- Lowering the graph before cutting it off preserves the genuine old
trace wherever the uncut graph was covered. No artificial far trace is used. -/
theorem lowered_graph_inside (u : Development P) {R S : Space → ℝ}
    {x : Space} (hs : event (S x) x ∈ u.dom) (hR : 0 ≤ R x) (hRS : R x ≤ S x) :
    event (R x) x ∈ u.dom := by
  have he : vertical (event (S x) x) (R x) = event (R x) x := by
    have ht := project_vertical (event (S x) x) (R x)
    have hproj : Cartesian.spaceProj 2 (event (S x) x) = x := by
      have h0 : Cartesian.spaceProj 2 dt = 0 := by
        funext j
        simp [Cartesian.spaceProj,dt,Cartesian.e]
      simp [event,map_add,map_smul,h0,Cartesian.spaceProj_spatial]
    have h := event_of_point (vertical (event (S x) x) (R x))
    rw [time_vertical,ht,hproj] at h
    exact h.symm
  rw [← he]
  exact u.segment _ hs ⟨hR,by simpa only [clock_event] using hRS⟩

/-- Near a nonflat part of the cut, strict physical wave-speed room at
the old trace suffices. No speed hypothesis is imposed on the old
solution in remote parts of its domain. -/
theorem edge_of_physical_trace (u : Development P) {R : Space → ℝ}
    (hR : ∀ x, 0 < R x)
    (trace : ∀ p ∈ u.dom, clock p = R (Cartesian.spaceProj 2 p) →
      ((R ∘ Cartesian.spaceProj 2) =ᶠ[𝓝 p] fun _ => R (Cartesian.spaceProj 2 p)) ∨
      (u.sol p ∈ oblique ∧
        ∀ j : Fin 3, |u.sol p (v j)| + ConeSpeed.speed (u.sol p) < 7/4)) :
    TiltedSeam.OldEdge (P).B u.sol u.dom (R ∘ Cartesian.spaceProj 2) (7/4) := by
  intro p hp he
  rcases trace p hp he with flat | ⟨ho,hs⟩
  · exact Or.inl flat
  · right
    let W := {z : State | z ∈ oblique ∧
      ∀ j : Fin 3, |z (v j)| + ConeSpeed.speed z < 7/4}
    have around : W ∈ 𝓝 (u.sol p) := by
      change ∀ᶠ z in 𝓝 (u.sol p), z ∈ oblique ∧
        ∀ j : Fin 3, |z (v j)| + ConeSpeed.speed z < 7/4
      have hob : ∀ᶠ z in 𝓝 (u.sol p), z ∈ oblique := oblique_open.mem_nhds ho
      refine hob.and (eventually_all.mpr ?_)
      intro j
      exact ((coord_smooth (v j) (u.sol p)).continuousAt.abs.add
        (ConeSpeed.speed_continuous ho.1)).eventually_lt continuousAt_const (hs j)
    have timepos : 0 < clock p := by
      rw [he]; exact hR _
    have cf := ((u.smooth p hp).contDiffAt (world_nhds timepos)).continuousAt
    have hspeed : SpeedBound P metric W (7/4) :=
      ConeSpeed.common_bound (fun _ h => h.1) (fun _ h => h.2)
        datum
    have hProp := contains_propagation (Q := P)
      (symmetric_on domain_open (Subset.refl Ω)) (fun _ hz => hz.1.1)
      (by norm_num : (1:ℝ) ≤ 7/4) hspeed
    filter_upwards [cf.tendsto.eventually around] with q hq
    exact fun w hw => hProp _ hq hw

/-- A tapered cut is covered by the real prefix on the core and the
flat entrance on the extra collar. Only the core needs the tilted
physical state/speed estimates. -/
theorem localized_cut_coverage (u : Development P) {R S : Space → ℝ}
    {center a L A : ℝ} (ha : 0 < a)
    (hR : ∀ x, a ≤ R x ∧ R x ≤ S x)
    (hflat : ∀ x, L < |x 0-center| → R =ᶠ[𝓝 x] fun _ => a)
    (hcore : ∀ x, |x 0-center| ≤ L → event (S x) x ∈ u.dom)
    (hcollar : ∀ x, L < |x 0-center| → |x 0-center| ≤ A → event a x ∈ u.dom) :
    ∀ x, |x 0-center| ≤ A → event (R x) x ∈ u.dom := by
  intro x hx
  by_cases h : |x 0-center| ≤ L
  · exact lowered_graph_inside u (hcore x h) (ha.le.trans (hR x).1) (hR x).2
  · rw [(hflat x (lt_of_not_ge h)).self_of_nhds]
    exact hcollar x (lt_of_not_ge h) hx

theorem localized_cut_edge (u : Development P) {R : Space → ℝ} {center a L : ℝ}
    (hR : ∀ x, 0 < R x)
    (hflat : ∀ x, L < |x 0-center| → R =ᶠ[𝓝 x] fun _ => a)
    (hcore : ∀ x, |x 0-center| ≤ L → event (R x) x ∈ u.dom →
      u.sol (event (R x) x) ∈ oblique ∧
        ∀ j : Fin 3, |u.sol (event (R x) x) (v j)| +
          ConeSpeed.speed (u.sol (event (R x) x)) < 7/4) :
    TiltedSeam.OldEdge (P).B u.sol u.dom (R ∘ Cartesian.spaceProj 2) (7/4) := by
  refine edge_of_physical_trace u hR (fun p hp he => ?_)
  let x := Cartesian.spaceProj 2 p
  by_cases h : |x 0-center| ≤ L
  · right
    have e : event (R x) x = p := by
      change clock p = R x at he
      rw [← he]
      exact event_of_point p
    have hh := hcore x h (e.symm ▸ hp)
    rwa [e] at hh
  · left
    have hh := hflat x (lt_of_not_ge h)
    have e : R x = a := hh.self_of_nhds
    change (R ∘ Cartesian.spaceProj 2) =ᶠ[𝓝 p] (fun _ => R x)
    rw [e]
    exact (Cartesian.spaceProj 2).continuous.continuousAt.tendsto.eventually hh

/-- Only the seam over a positive raised margin is supplied by the
physical solution. There is no agreement hypothesis on a space-time overlap. -/
theorem attach_actual (u : Development P) (hu : Greatest u)
    {K : Set State} {R T : Space → ℝ} {g : Datum} {r : ℝ} {V : Field}
    (sol : Solution K r R g V)
    (hSafe : Safe K)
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
    simpa only [G,X,Function.comp_apply,graph_shift (datum := datum)] using hRp i (X p)
  have Tp (i : Fin 2) (p : Point) : H (p+(P).period i • Cartesian.e (some i.succ)) = H p := by
    simpa only [H,X,Function.comp_apply,graph_shift (datum := datum)] using hTp i (X p)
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
      (physical_equation (datum := datum)).mpr ⟨u.safe rp.1,u.solves p rp.1 ht⟩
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
    · exact fun p hl ht => (hSafe _ (sol.values p (hrng p hl ht).le)).1
    · exact fun p hl ht => ((physical_equation (datum := datum)).mp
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

end MHDFourCusp.MHD.GraphVector

#print axioms MHDFourCusp.MHD.GraphVector.attach_actual

