import LowSpatial

/-!
# Differentiability of the lower order fluxes

The transverse energy uses Y directly, so all three flux components
are regular at zero spacing. Only the normal component differentiates
the multiplier.
-/
namespace Cusp.StripNorm
open Chain Frame Column
open scoped ContDiff

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {q r : D → Q ι E} {η : D → ℝ} {x : D}

theorem chartLower_smooth (e : κ → D) (α : List κ) (n : Dir ι)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hb : b.RegularAt (q x)) (hS : ContDiffAt ℝ 1 S (q x)) (hη : ContDiffAt ℝ 1 η x) :
    ContDiffAt ℝ 1 (chartLower e q r b S η α n) x := by
  let c := fun z => b.coeff (q z)
  let w := mixed e α (q-r)
  have hw : ContDiffAt ℝ 1 w x :=
    (Composition.smooth e α (q := q-r) (hq.sub hr)).contDiffAt.of_le (by simp)
  have hA : ContDiffAt ℝ 1 (fun z => S (q z)) x :=
    hS.comp x (hq.contDiffAt.of_le (by simp))
  have hc := hb.smooth
  have hj : ContDiffAt ℝ 1 (fun z => (c z).J) x :=
    (hc.J.comp x hq.contDiffAt).of_le (by simp)
  have hV : ContDiffAt ℝ 1 (fun z => (c z).V) x :=
    (hc.V.comp x hq.contDiffAt).of_le (by simp)
  have hY (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).Y (column (w z)) i) x :=
    (contDiffAt_pi.mp hw.snd.snd.snd i).sub ((contDiffAt_pi.mp hw.snd.fst.snd i).smul hV)
  have hsq : ContDiffAt ℝ 1
      (fun z => TransportFlux.square (c z) (column (w z)) (S (q z))) x :=
    ContDiffAt.sum fun i _ => (hA.clm_apply (hY i)).clm_apply (hY i)
  cases n with
  | t => exact contDiffAt_const
  | y i =>
    have hd : ContDiffAt ℝ 1 (fun z => (c z).d i) x :=
      ((hc.d i).comp x hq.contDiffAt).of_le (by simp)
    exact (hj.mul hd).neg.mul hsq
  | a =>
    have hs : ContDiffAt ℝ 1 (fun z => (c z).σ) x :=
      (hc.σ.comp x hq.contDiffAt).of_le (by simp)
    have hM : ContDiffAt ℝ 1 (fun z => (c z).M) x :=
      (hc.M.comp x hq.contDiffAt).of_le (by simp)
    have hC (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).C i) x :=
      ((hc.transverse i).comp x hq.contDiffAt).of_le (by simp)
    have hZ : ContDiffAt ℝ 1 (fun z => (c z).Z (column (w z))) x :=
      (hM.clm_apply hw.snd.snd.fst).add
        (ContDiffAt.sum fun i _ => (hC i).clm_apply (hY i))
    have hMZ := hM.clm_apply hZ
    have htest := hA.clm_apply (hZ.sub (hη.smul hMZ))
    exact (((hj.mul hs).mul (htest.clm_apply hZ)).add (htest.clm_apply hMZ)).add
      ((hj.mul hs).mul hsq)

end Cusp.StripNorm
