import MHDFourCusp.TiltedJointCurl
import MHDFourCusp.TiltedGeometryBalance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiability of the three currents

Only the clock and the solution germs enter the argument. We keep
the normal correction in the flux and differentiate the transported
quadratic form in all directions on the tilted cell.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureEnergy (Dir Col Flux Graph Box)
open PressureRows (Chart Axis D dy)
open Geometric (Gₐ Gᵢ Xa)
open Recovery.Product
open LowerMaterial (rate rho tiltP)
open scoped ContDiff

theorem geometric_C1 (q : Chart) (H : Point → Col) (p : Point)
    (h : PressureWord.Smooth q p) (hH : Graph.ColumnC1 H p) (j : Dir) :
    ContDiffAt ℝ 1 (geometricColumnCurrent q H j) p := by
  let A₀ := A q
  let c₀ := c q
  have hcomp (v w : Point → State) (hv : ContDiffAt ℝ 1 v p)
      (hw : ContDiffAt ℝ 1 w p) :
      ContDiffAt ℝ 1 (fun z => GeoFlux.component (c₀ z) (A₀ z) (v z) (w z) j) p := by
    have ha := h.frame.A
    cases j with
    | t => exact (ha.clm_apply hv).clm_apply hv
    | a =>
      exact ((h.frame.drift).mul ((ha.clm_apply hv).clm_apply hv)).add
        ((h.frame.J).mul ((ha.clm_apply hw).clm_apply
          ((h.frame.M).clm_apply hw)))
    | y i => exact (ha.clm_apply hv).clm_apply ((h.frame.D i).clm_apply hv)
  have hx : ContDiffAt ℝ 1 (fun z => Xa (c₀ z) (H z)) p :=
    ((h.frame.J).smul hH.dv).add
      (ContDiffAt.sum (s := Finset.univ)
        (f := fun i z => (H z).k i • (c₀ z).Ri i)
        (fun i _ => (hH.k i).smul ((h.geo_polar i))))
  have hGa : ContDiffAt ℝ 1 (fun z => Gₐ (c₀ z) (H z)) p :=
    ((h.frame.J).smul hx).sub
      (hH.j.smul (h.frame.R))
  have hY (i : Axis) : ContDiffAt ℝ 1 (fun z => (c₀ z).Y (H z) i) p := h.frame.Y hH i
  have hGi (i : Axis) : ContDiffAt ℝ 1 (fun z => Gᵢ (c₀ z) (H z) i) p :=
    ((h.frame.J).smul (hY i)).sub
      ((hH.k i).smul (h.frame.R))
  exact (hcomp _ _ hGa hx).add (ContDiffAt.sum (s := Finset.univ)
    (f := fun i z => GeoFlux.component (c₀ z) (A₀ z) (Gᵢ (c₀ z) (H z) i)
      ((c₀ z).Y (H z) i) j)
    (fun i _ => hcomp _ _ (hGi i) (hY i)))

def liftCurrent (B : Flux) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) : Flux
  | .t => fun x => B .t (affineClock t d₀ g x) -
      ∑ i : Axis, lowerClockSlope t g x i * B (.y i) (affineClock t d₀ g x)
  | .a => fun x => g x * B .a (affineClock t d₀ g x)
  | .y i => fun x => g x * B (.y i) (affineClock t d₀ g x)

private theorem lift_C1 (B : Flux) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (hg : ContDiffAt ℝ 2 g x)
    (hB : ∀ j, ContDiffAt ℝ 1 (B j) (affineClock t d₀ g x)) :
    ∀ j, ContDiffAt ℝ 1 (liftCurrent B t d₀ g j) x := by
  let F := affineClock t d₀ g
  have hg₁ : ContDiffAt ℝ 1 g x := hg.of_le (by decide)
  have hF : ContDiffAt ℝ 1 F x := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiffAt_id.add ((t.contDiff.contDiffAt.mul (hg₁.sub contDiffAt_const)).smul
      contDiffAt_const)).add contDiffAt_const
  have ha (i : Axis) : ContDiffAt ℝ 1 (fun y => lowerClockSlope t g y i) x := by
    unfold lowerClockSlope D
    exact t.contDiff.contDiffAt.mul
      ((hg.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)
  intro j
  cases j with
  | t =>
    unfold liftCurrent
    exact ((hB .t).comp x hF).sub
      (ContDiffAt.sum fun i _ => (ha i).mul ((hB (.y i)).comp x hF))
  | a => exact hg₁.mul ((hB .a).comp x hF)
  | y i => exact hg₁.mul ((hB (.y i)).comp x hF)

variable {k : Cut} {x : Point} {m ε M L c P A B K C : ℝ}

theorem Germs.smooth_F (hg : k.Germs x) : ContDiffAt ℝ ∞ k.F x := by
  have ht : ContDiffAt ℝ ∞ (fun y => k.t y) x := k.t.contDiff.contDiffAt
  unfold F affineClock PressureRows.clockChange
  exact (contDiffAt_id.add ((ht.mul (hg.lapse.sub contDiffAt_const)).smul
    contDiffAt_const)).add contDiffAt_const

namespace AtPoint
variable (h : k.AtPoint ε M L x)
include h

theorem column (hg : k.Germs x) (α : Word) : Graph.ColumnC1 (k.W α) (k.F x) :=
  entranceWordColumn_C1 k.q k.t k.d₀ k.g α x h.clock h.inverse.self_of_nhds.1
    h.inverse.self_of_nhds.2 hg.lapse hg.image hg.smooth

theorem material_C1 (hg : k.Germs x) (a : k.G.FrameC1 (k.F x)) (α : Word) (i : Axis) :
    ContDiffAt ℝ 1 (LowerMaterial.U k.G (k.W α) k.t k.d₀ k.g i) x := by
  have b := h.column hg α
  have hf : ContDiffAt ℝ 1 k.F x := hg.smooth_F.of_le (by simp)
  have hd : ContDiffAt ℝ 2 k.g x := hg.lapse.of_le (by decide)
  have ha (j : Axis) : ContDiffAt ℝ 1 (fun y => lowerClockSlope k.t k.g y j) x := by
    unfold lowerClockSlope D
    exact k.t.contDiff.contDiffAt.mul
      ((hd.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)
  have hρ : ContDiffAt ℝ 1 (LowerMaterial.rate k.G k.t k.d₀ k.g) x := by
    unfold LowerMaterial.rate LowerMaterial.rho
    exact contDiffAt_const.add (ContDiffAt.sum fun j _ => (ha j).mul ((a.d j).comp x hf))
  have hP : ContDiffAt ℝ 1 (fun y => (k.G.c (k.F y)).P) x := by
    change ContDiffAt ℝ 1 (fun y => ContinuousLinearMap.id ℝ State -
      k.q.e.ℓ.smulRight (k.G.q (k.F y)).R) x
    exact contDiffAt_const.sub (contDiffAt_const.smulRight (a.R.comp x hf))
  exact (hρ.smul ((a.Y b i).comp x hf)).sub
    (((ha i).smul hP).clm_apply ((a.Z b).comp x hf))

theorem low_C1 (hg : k.Germs x) (a : k.G.FrameC1 (k.F x)) (α : Word) (j : Dir) :
    ContDiffAt ℝ 1 (k.lowFlux α j) x := by
  have b := h.column hg α
  have hf : ContDiffAt ℝ 1 k.F x := hg.smooth_F.of_le (by simp)
  have hd : ContDiffAt ℝ 2 k.g x := hg.lapse.of_le (by decide)
  let U := LowerMaterial.U k.G (k.W α) k.t k.d₀ k.g
  have hD : ContDiffAt ℝ 1 (LowerMaterial.defect k.G (k.W α) k.t k.d₀ k.g) x := by
    have hA : ContDiffAt ℝ 1 (k.G.fields.A ∘ k.F) x := a.A.comp x hf
    have hS : ContDiffAt ℝ 1 (LowerMaterial.square (k.G.fields.A ∘ k.F) U) x :=
      ContDiffAt.sum (s := Finset.univ) (f := fun i y => k.G.fields.A (k.F y) (U i y) (U i y))
        fun i _ => (hA.clm_apply (h.material_C1 hg a α i)).clm_apply (h.material_C1 hg a α i)
    exact hS.sub ((a.squareY b).comp x hf)
  have hF := lift_C1 (k.G.current (k.W α)) k.t k.d₀ k.g x hd (a.current b)
  have hT := lift_C1 k.G.advector k.t k.d₀ k.g x hd a.advector
  have hC := lowerFluxCorrection_smooth k.G (k.W α) k.t k.d₀ k.g x hd a b h.speed h.slope
  cases j with
  | t => exact (hF .t).add ((hT .t).mul hD)
  | a => exact ((hF .a).sub hC).add ((hT .a).mul hD)
  | y i => exact (hF (.y i)).add ((hT (.y i)).mul hD)

theorem aux_C1 (hg : k.Germs x) (α : Word) (j : Dir) :
    ContDiffAt ℝ 1 (k.auxFlux α j) x := by
  have hU : ContDiffAt ℝ 1 (fun y => (pulledStateJet k.q k.F α y).1) x :=
    ((jet_smooth h.smooth α).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).fst
  have hΦ : ContDiffAt ℝ 1 (pulledPositionJet k.q k.F α) x :=
    (jet_smooth (hg.smooth.graph.comp x hg.smooth_F) α).of_le (by simp)
  have ht := lift_C1 (geometricColumnCurrent k.q (k.W α)) k.t k.d₀ k.g x
    (hg.lapse.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
    (geometric_C1 k.q (k.W α) (k.F x) hg.smooth (h.column hg α))
  cases j with
  | t => exact ((ContDiffAt.norm_sq ℝ hU).add (hΦ.pow 2)).add (ht .t)
  | a => exact ht .a
  | y i => exact ht (.y i)

end AtPoint

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem material_C1 (hg : k.Germs x) (α : Word) (i : Axis) :
    ContDiffAt ℝ 1 (LowerMaterial.U k.G (k.W α) k.t k.d₀ k.g i) x :=
  h.point.material_C1 hg h.transport.frame α i

theorem low_C1 (hg : k.Germs x) (α : Word) (j : Dir) :
    ContDiffAt ℝ 1 (k.lowFlux α j) x :=
  h.point.low_C1 hg h.transport.frame α j

theorem aux_C1 (hg : k.Germs x) (α : Word) (j : Dir) :
    ContDiffAt ℝ 1 (k.auxFlux α j) x :=
  h.point.aux_C1 hg α j

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.low_C1
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.aux_C1
