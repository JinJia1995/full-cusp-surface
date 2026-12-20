import FrozenRows
import JointEnergy
import GeoContinuous

/-!
# Continuity of the top order flux derivatives

Each coordinate flux is the restriction of a single spacetime
function. Its two columns use the same commuted graph difference.
The only division is by the positive spacing in the corrected column.
The choice of the local part of the equation does not enter this flux.
-/
namespace Cusp.StripNorm

open Chain Frame Column MeasureTheory Set
open scoped ContDiff
noncomputable section

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

def chartFlux (e : κ → D) (q r : D → Q ι E) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (α : List κ) (ν : Dir ι) (x : D) : ℝ :=
  let c := b.coeff (q x)
  let w := column (mixed e α (q-r) x)
  let F := ColumnFlux.matrix c (S (q x)) ν
  F (c.Z w) (c.Z w) + ∑ i, F (Corrected.B c w i) (Corrected.B c w i)

/-- Apply the time, label or transverse principal matrix to a smooth
column before pairing with the symmetrizer. -/
theorem principal_apply_smooth (ν : Dir ι) (hq : ContDiff ℝ ∞ q)
    (hb : b.RegularAt (q x)) {v : D → E} (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun z => ColumnFlux.principal (b.coeff (q z)) ν (v z)) x := by
  have hc := hb.smooth
  have hj : ContDiffAt ℝ 1 (fun z => (b.coeff (q z)).J) x :=
    (hc.J.comp x hq.contDiffAt).of_le (by simp)
  cases ν with
  | t => exact hj.smul hv
  | a =>
    have hs : ContDiffAt ℝ 1 (fun z => (b.coeff (q z)).σ) x :=
      (hc.σ.comp x hq.contDiffAt).of_le (by simp)
    have hm : ContDiffAt ℝ 1 (fun z => (b.coeff (q z)).M) x :=
      (hc.M.comp x hq.contDiffAt).of_le (by simp)
    exact ((hj.mul hs).smul hv).add (hm.clm_apply hv)
  | y i =>
    have hd : ContDiffAt ℝ 1 (fun z => (b.coeff (q z)).D i) x :=
      ((hc.D i).comp x hq.contDiffAt).of_le (by simp)
    exact hj.smul (hd.clm_apply hv)

theorem chartFlux_smooth (e : κ → D) (α : List κ) (ν : Dir ι)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hb : b.RegularAt (q x)) (hS : ContDiffAt ℝ 1 S (q x))
    (hJ : (q x).2.1.1 ≠ 0) :
    ContDiffAt ℝ 1 (chartFlux e q r b S α ν) x := by
  let c := fun z => b.coeff (q z)
  let w := mixed e α (q-r)
  have hw : ContDiffAt ℝ 1 w x :=
    (Composition.smooth e α (q := q-r) (hq.sub hr)).contDiffAt.of_le (by simp)
  have hA : ContDiffAt ℝ 1 (fun z => S (q z)) x :=
    hS.comp x (hq.contDiffAt.of_le (by simp))
  have hc := hb.smooth
  have hj : ContDiffAt ℝ 1 (fun z => (c z).J) x :=
    (hc.J.comp x hq.contDiffAt).of_le (by simp)
  have hM : ContDiffAt ℝ 1 (fun z => (c z).M) x :=
    (hc.M.comp x hq.contDiffAt).of_le (by simp)
  have hR : ContDiffAt ℝ 1 (fun z => (c z).R) x :=
    (hc.R.comp x hq.contDiffAt).of_le (by simp)
  have hV : ContDiffAt ℝ 1 (fun z => (c z).V) x :=
    (hc.V.comp x hq.contDiffAt).of_le (by simp)
  have hC (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).C i) x :=
    ((hc.transverse i).comp x hq.contDiffAt).of_le (by simp)
  have hk (i : ι) : ContDiffAt ℝ 1 (fun z => (column (w z)).k i) x :=
    contDiffAt_pi.mp hw.snd.fst.snd i
  have hy (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).Y (column (w z)) i) x :=
    (contDiffAt_pi.mp hw.snd.snd.snd i).sub ((hk i).smul hV)
  have hz : ContDiffAt ℝ 1 (fun z => (c z).Z (column (w z))) x :=
    (hM.clm_apply hw.snd.snd.fst).add
      (ContDiffAt.sum fun i _ => (hC i).clm_apply (hy i))
  have hB (i : ι) : ContDiffAt ℝ 1 (fun z => Corrected.B (c z) (column (w z)) i) x :=
    (hy i).sub (((hk i).div hj hJ).smul hR)
  have pair {v : D → E} (hv : ContDiffAt ℝ 1 v x) :
      ContDiffAt ℝ 1 (fun z => ColumnFlux.matrix (c z) (S (q z)) ν (v z) (v z)) x :=
    (hA.clm_apply hv).clm_apply (principal_apply_smooth ν hq hb hv)
  exact (pair hz).add (ContDiffAt.sum fun i _ => pair (hB i))

variable [DecidableEq κ]

theorem AtPoint.flux_line (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (ψ : D → ℝ) (α : List κ) (ξ : ℝ) (L : Coupling.Pieces ι E) (ν : Dir ι) :
    (h.jet ψ α ξ L).flux ν =
      chartFlux e q r b S α ν ∘ FromGraph.line x (e (direction t a y ν)) := rfl

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {X : ℝ → Ω → D} {χ : Ω → ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ} {d N : ℕ}
  {K : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ τ M H : ℝ}

theorem Window.flux_continuous [Fintype κ]
    (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (α : List κ) (ν : Dir ι) :
    Continuous (fun z => deriv
      (((h z).jet ψ α (χ z) (Frozen.rows e t a y b q r (X τ z) α)).flux ν) 0) := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  simp only [AtPoint.flux_line]
  exact line_deriv_continuous (e (direction t a y ν)) hx fun z =>
    chartFlux_smooth e α ν w.graph w.ref (h z).regular (w.metric _ (w.here τ ht z)) (h z).positive.ne'

end
end Cusp.StripNorm
