import MHDFourCusp.GeneralTerminalTraces
import MHDFourCusp.RaisedRays
import MHDFourCusp.GeneralPlaneImpact

/-!
# From an attained rectangle to a physical cubic cusp

Take the full set of principal labels for the continuation test.
Only a smaller strip around the distinguished minimizer is needed for
the traces. Their coincidence before the top fixes the limiting ray.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Interaction PlaneEquations Localization.Profile
open PlaneEndpoint (J V G A)
open Regional (Attained TerminalBounds)
open PlaneRays (Background X)
open scoped ContDiff

variable {i : Family} {b E δ r g ε T C A₀ s B : ℝ} {K : Set State}
    {U : Field} {R : ℝ → ℝ} {d : Localization.Profile}

def principal (d : Localization.Profile) (δ ε T A₀ : ℝ) :=
  Ico (d.time ε-δ) T ×ˢ Icc (-A₀) A₀

theorem plane_rectangle (hk : IsCompact K) (ho : K ⊆ oblique)
    (bg : Background R U b K) (start : 0 ≤ s) (late : s ≤ d.time ε - δ)
    (ht : T ∈ Ioc (d.time ε - δ) (d.time ε + δ))
    (room : |d.a₀|+r ≤ A₀)
    (attain : ∀ y x, y ∈ Ico 0 T → |x| ≤ A₀ → Attained R U i y x)
    (last : ∀ m > (0:ℝ), (∀ q ∈ principal d δ ε T A₀, m ≤ spacing (X U i) q) →
      d.time ε + δ ≤ T)
    (jet : ∀ q : Point, Attained R U i q.1 q.2 → s ≤ q.1 → |q.2| ≤ A₀ →
      let Y := X U i
      0 < spacing Y q ∧ Mixed.Bounds i U Y q 6 3 B ε ∧
      d.Spacing E ε q.1 q.2 (spacing Y q) ∧
      d.First E ε q.1 q.2 (deriv (J Y q.1) q.2) ∧
      d.Second E ε q.1 q.2 (deriv (deriv (J Y q.1)) q.2) ∧
      d.TimeRate E ε q.2 (fderiv ℝ (spacing Y) q (1,0)) ∧
      d.Position E ε q.1 q.2 (Y q) ∧ d.Wave g E ε q.2 (amplitude i U Y q))
    {w : FirstContact.Window} (hw : w.left = d.time ε - δ)
    (hb : w.band = Icc (d.a₀-r) (d.a₀+r)) (hi : w.inside = Ioo (d.a₀-r) (d.a₀+r))
    (endpoint : ∀ T H J' X' v' G' A', d.JetRegion (Icc (-A₀) A₀) E δ r g ε T H J' X' v' G' A' →
      ∃ a, d.Cusp δ r g ε T C J' X' v' G' a) :
    ∃ a x, PlaneCusp d i b E δ r g ε T C (Icc (-A₀) A₀)
      (principal d δ ε T A₀) U (X U i) a x := by
  let H := principal d δ ε T A₀
  let Y := X U i
  have common : d.strip δ r ε T ⊆ H := by
    intro q hq
    refine ⟨hq.1,?_,?_⟩
    · linarith only [hq.2.1,neg_le_abs d.a₀,room]
    · linarith only [hq.2.2,le_abs_self d.a₀,room]
  have live (q : Point) (hq : q ∈ H) : Attained R U i q.1 q.2 :=
    attain _ _ ⟨start.trans (late.trans hq.1.1),hq.1.2⟩ (abs_le.mpr hq.2)
  have sol (q : Point) (hq : q ∈ H) : SolutionAt b U (graph Y q) :=
    bg.physical _ (live q hq).below
  have ray (q : Point) (hq : q ∈ H) : CharacteristicAt i U Y q := (live q hq).characteristic
  have state (q : Point) (hq : q ∈ d.strip δ r ε T) : pulled U Y q ∈ K :=
    bg.states _ (live _ (common hq)).below
  have fee (q : Point) (hq : q ∈ H) :=
    jet q (live q hq) (late.trans hq.1.1) (abs_le.mpr hq.2)
  have cost : TerminalBounds i U Y (d.strip δ r ε T) :=
    TerminalBounds.rectangle hk ho (fun _ h => sol _ (common h))
      (fun _ h => ray _ (common h)) (fun _ h => (live _ (common h)).travel.smooth.of_le (by decide))
      state (fun _ h => (fee _ (common h)).2.1)
  have reg := open_terminal (d := d) (E := E) (g := g) (S := Icc (-A₀) A₀) ht
    (fun _ h => h.1) (fun _ h => h.2) common sol ray (fun _ h => (fee _ h).1) last
    (fun _ h => (fee _ h).2.2) hk.isClosed ho state cost
  obtain ⟨J',X',v',G',A',past,tracks,region⟩ := reg.extend hw hb hi
  obtain ⟨a,cusp⟩ := endpoint T H J' X' v' G' A' region
  obtain ⟨z,hz,v,values,waves,coef,_⟩ := terminal_trace ht.1 hk.isClosed ho state cost cusp.interior
  obtain ⟨hg,inc⟩ := actual_incoming past region cusp sol ray hz values waves coef
  obtain ⟨M,hM,curv⟩ := past.lipschitz_curvature region reg
  obtain ⟨h₁,h₂,h₃,hpos⟩ := cusp.derivatives tracks
  exact ⟨a,X' T a,J',X',v',G',A',z,v,past,tracks,region,cusp,rfl,hg,inc,inc.coefficient,
    inc.coefficient_ne,physical_singular past region cusp inc,cusp.increasing region tracks,
    h₁,h₂,h₃,hpos,M,hM,fun _ hy => cusp.expansion region tracks hM curv hy⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.plane_rectangle
