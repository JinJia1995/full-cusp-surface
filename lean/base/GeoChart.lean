import ChartRemainder
import GraphFrames

/-!
# The geometric flux in graph coordinates

The time component contains the geometric squares. In the normal
component the kernel identity has already removed the division by J.
Consequently each component is continuously differentiable at a regular
graph value, even at zero spacing.
-/

namespace Cusp.StripNorm
open Frame Chain Column Geometric
open scoped ContDiff
noncomputable section

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {q r : D → Q ι E} {φ ψ : D → ℝ} {x : D}

def chartGeoFlux (e : κ → D) (q r : D → Q ι E) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (α : List κ) (ν : Dir ι) (x : D) : ℝ :=
  GeoFlux.flux (b.coeff (q x)) (S (q x)) (column (mixed e α (q-r) x)) ν

theorem chartGeoFlux_line (e : κ → D) (t a : κ) (y : ι → κ) (q r : D → Q ι E)
    (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E) (α : List κ)
    (x : D) (ν : Dir ι) :
    GeoFlux.totalFlux (lines e t a y b q r α x) (lineSymm e t a y S q x) ν =
      chartGeoFlux e q r b S α ν ∘ FromGraph.line x (e (direction t a y ν)) := rfl

theorem geo_component_smooth (ν : Dir ι) (hq : ContDiff ℝ ∞ q)
    (hb : b.RegularAt (q x)) (hS : ContDiffAt ℝ 1 S (q x))
    {v u : D → E} (hv : ContDiffAt ℝ 1 v x) (hu : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1
      (fun z => GeoFlux.component (b.coeff (q z)) (S (q z)) (v z) (u z) ν) x := by
  have hA : ContDiffAt ℝ 1 (fun z => S (q z)) x :=
    hS.comp x (hq.contDiffAt.of_le (by simp))
  have hc := hb.smooth
  cases ν with
  | t => exact (hA.clm_apply hv).clm_apply hv
  | a =>
    have hs : ContDiffAt ℝ 1 (fun z => (b.coeff (q z)).σ) x :=
      (hc.σ.comp x hq.contDiffAt).of_le (by simp)
    have hj : ContDiffAt ℝ 1 (fun z => (b.coeff (q z)).J) x :=
      (hc.J.comp x hq.contDiffAt).of_le (by simp)
    have hm : ContDiffAt ℝ 1 (fun z => (b.coeff (q z)).M) x :=
      (hc.M.comp x hq.contDiffAt).of_le (by simp)
    exact (hs.mul ((hA.clm_apply hv).clm_apply hv)).add
      (hj.mul ((hA.clm_apply hu).clm_apply (hm.clm_apply hu)))
  | y i =>
    have hd : ContDiffAt ℝ 1 (fun z => (b.coeff (q z)).D i) x :=
      ((hc.D i).comp x hq.contDiffAt).of_le (by simp)
    exact (hA.clm_apply hv).clm_apply (hd.clm_apply hv)

theorem chartGeoFlux_smooth (e : κ → D) (α : List κ) (ν : Dir ι)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hb : b.RegularAt (q x)) (hS : ContDiffAt ℝ 1 S (q x)) :
    ContDiffAt ℝ 1 (chartGeoFlux e q r b S α ν) x := by
  let c := fun z => b.coeff (q z)
  let u := mixed e α (q-r)
  have hw : ContDiffAt ℝ 1 u x :=
    (Composition.smooth e α (q := q-r) (hq.sub hr)).contDiffAt.of_le (by simp)
  have hc := hb.smooth
  have hj : ContDiffAt ℝ 1 (fun z => (c z).J) x :=
    (hc.J.comp x hq.contDiffAt).of_le (by simp)
  have hR : ContDiffAt ℝ 1 (fun z => (c z).R) x :=
    (hc.R.comp x hq.contDiffAt).of_le (by simp)
  have hV : ContDiffAt ℝ 1 (fun z => (c z).V) x :=
    (hc.V.comp x hq.contDiffAt).of_le (by simp)
  have hRi (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).Ri i) x :=
    ((hc.Ri i).comp x hq.contDiffAt).of_le (by simp)
  have hk (i : ι) : ContDiffAt ℝ 1 (fun z => (column (u z)).k i) x :=
    contDiffAt_pi.mp hw.snd.fst.snd i
  have hy (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).Y (column (u z)) i) x :=
    (contDiffAt_pi.mp hw.snd.snd.snd i).sub ((hk i).smul hV)
  have hx : ContDiffAt ℝ 1 (fun z => Xa (c z) (column (u z))) x :=
    (hj.smul hw.snd.snd.fst).add (ContDiffAt.sum fun i _ => (hk i).smul (hRi i))
  have ha : ContDiffAt ℝ 1 (fun z => Gₐ (c z) (column (u z))) x :=
    (hj.smul hx).sub (hw.snd.fst.fst.smul hR)
  have hi (i : ι) : ContDiffAt ℝ 1 (fun z => Gᵢ (c z) (column (u z)) i) x :=
    (hj.smul (hy i)).sub ((hk i).smul hR)
  exact (geo_component_smooth ν hq hb hS ha hx).add
    (ContDiffAt.sum fun i _ => geo_component_smooth ν hq hb hS (hi i) (hy i))

def chartValueSquare (e : κ → D) (q r : D → Q ι E) (φ ψ : D → ℝ)
    (α : List κ) (x : D) : ℝ :=
  ‖(mixed e α (q-r) x).1‖ ^ 2 + mixed e α (φ-ψ) x ^ 2

omit [DecidableEq ι] in
theorem chartValueSquare_smooth (e : κ → D) (α : List κ)
    (hu : ContDiff ℝ ∞ (q-r)) (hf : ContDiff ℝ ∞ (φ-ψ))
    (hNorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2)) :
    ContDiff ℝ 1 (chartValueSquare e q r φ ψ α) := by
  have hw : ContDiff ℝ 1 (mixed e α (q-r)) := (Composition.smooth e α hu).of_le (by simp)
  have hp : ContDiff ℝ 1 (mixed e α (φ-ψ)) := (Composition.smooth e α hf).of_le (by simp)
  exact (hNorm.comp hw.fst).add (hp.pow 2)

theorem baseSquare_split (e : κ → D) (q r : D → Q ι E) (φ ψ : D → ℝ)
    (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E) (α : List κ) :
    baseSquare e q r φ ψ b S α =
      chartValueSquare e q r φ ψ α + chartGeoFlux e q r b S α .t := rfl

end
end Cusp.StripNorm
